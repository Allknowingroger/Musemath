#!/usr/bin/env python3
"""Certified lower bound lambda >= 167/50 = 3.34 for Klarner's constant.

Explicitly NON-PROGRESS: the brief's known bounds are
4.00253 <= lambda <= 4.5238.  The lower bound computed here (3.34) is
weaker than the known 4.00253, and the upper endpoint 4.5238 is CITED
from the brief (Bui 2026), not computed here.  This file only certifies
the enclosure [3.34, 4.5238] with the lower end proved below.

Method (width-7 strip transfer matrix, Perron vector certificate).

Count placements of cells in a strip of 7 rows, columns 0..k-1, every
column nonempty, such that every connected component meets the last
column.  A state is (mask, partition) where mask is the set of occupied
rows in the current column and the partition records which of those
cells are connected through the columns processed so far.  Adding a
nonempty next mask merges blocks via vertical adjacency inside the new
column and horizontal adjacency to the old column; the transition is
forbidden if some old block has no horizontal edge to the new column
(such a block could never reach later columns: any grid path from
columns < t to columns > t passes through column t).  Walks of this
automaton are therefore in bijection with the placements above (the
initial partition is the vertical components of the first mask).

Let M[i][j] = z^(cells in mask_i) if j -> i is a transition, else 0,
with z = 50/167.  This program computes a positive integer vector v
(by floating-point power iteration, then rounding up) and verifies in
exact integer arithmetic that

    sum_i M[i][j] * v[i] >= v[j]    for every state j.        (*)

Fix the initial state s0 = (mask {0}, one block) and put
x^(k) = M^(k-1) e_{s0}.  By (*) v^T x^(k) is nondecreasing in k, hence
>= v[s0] > 0, while v^T x^(k) <= (max v) * sum_i x^(k)_i.  Now
sum_i x^(k)_i = sum_n a[n,k] z^(n-1), where a[n,k] is the number of
placements above with k columns and n cells (k <= n <= 7k).  Hence
sum_n a[n,k] z^n >= c for a constant c > 0 independent of k.

Appending one full column of 7 cells on the right turns each such
placement into a connected polyomino of n+7 cells (every component
meets the last column, hence touches the full column), injectively for
fixed n, k (delete the last column to invert).  A free polyomino of
size N has at most 7 placements in the strip (vertical translates;
horizontal position is fixed by the column range), so
a[n,k] <= 7 * A(n+7), where A(N) counts free polyominoes.  Thus for
every k some N in [k+7, 7k+7] has
7 * A(N) * z^(N-7) >= c / (6k+1), i.e.
A(N)^(1/N) >= (1/z) * (c z^7 / (7(6k+1)))^(1/N).
Letting k -> infinity (so N -> infinity) and using A(N)^(1/N) -> lambda
(the limit stated in the brief) gives lambda >= 1/z = 167/50 = 3.34.

The floating-point power iteration is only used to *find* v; the
certificate is the exact integer verification of (*), so no rounding
error enters the proof.  As an implementation check, the DP counts of
connected strip placements are also compared against brute-force
enumeration for small strips below.
"""

import json
from collections import Counter, defaultdict

import numpy as np

W = 7
Z_NUM, Z_DEN = 50, 167  # z = 50/167, lower bound 167/50 = 3.34


def partitions_of(rows):
    rows = list(rows)
    if not rows:
        yield []
        return
    first, rest = rows[0], rows[1:]
    for part in partitions_of(rest):
        for i in range(len(part)):
            q = [list(b) for b in part]
            q[i] = [first] + q[i]
            yield q
        yield [[first]] + [list(b) for b in part]


def build(w):
    """States and transitions of the strip automaton of width w."""
    states, index = [], {}
    for mask in range(1, 1 << w):
        rows = [r for r in range(w) if mask >> r & 1]
        for part in partitions_of(rows):
            key = (mask, tuple(sorted(tuple(sorted(b)) for b in part)))
            index[key] = len(states)
            states.append(key)
    transitions = []  # (target i, source j, cells in target mask)
    for j, (mask, part) in enumerate(states):
        block_of = {}
        for bi, block in enumerate(part):
            for r in block:
                block_of[r] = bi
        for nmask in range(1, 1 << w):
            nrows = [r for r in range(w) if nmask >> r & 1]
            pos = {r: t for t, r in enumerate(nrows)}
            parent = list(range(len(part) + len(nrows)))

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            def union(a, b):
                a, b = find(a), find(b)
                if a != b:
                    parent[a] = b

            for t, r in enumerate(nrows):
                if r + 1 in pos:
                    union(len(part) + t, len(part) + pos[r + 1])
            touched = set()
            for t, r in enumerate(nrows):
                if mask >> r & 1:
                    union(len(part) + t, block_of[r])
                    touched.add(block_of[r])
            if len(touched) < len(part):
                continue  # an old component would be permanently closed
            groups = {}
            for t, r in enumerate(nrows):
                groups.setdefault(find(len(part) + t), []).append(r)
            npart = tuple(sorted(tuple(sorted(v)) for v in groups.values()))
            transitions.append((index[(nmask, npart)], j, len(nrows)))
    return states, transitions


def initial_state(index, mask, w):
    rows = [r for r in range(w) if mask >> r & 1]
    comps, seen = [], set()
    for r in rows:
        if r in seen:
            continue
        comp, stack = [], [r]
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            for y in (x - 1, x + 1):
                if y in rows and y not in seen:
                    stack.append(y)
        comps.append(tuple(sorted(comp)))
    return index[(mask, tuple(sorted(comps)))]


def validate_dp():
    """DP walk counts vs brute force for small strips."""
    for w, k in [(3, 4), (4, 3)]:
        states, transitions = build(w)
        index = {s: i for i, s in enumerate(states)}
        dp = defaultdict(Counter)
        for mask in range(1, 1 << w):
            s = initial_state(index, mask, w)
            dp[s][bin(mask).count("1")] += 1
        adj = defaultdict(list)
        for i, j, c in transitions:
            adj[j].append((i, c))
        for _ in range(k - 1):
            ndp = defaultdict(Counter)
            for j, cnt in dp.items():
                for i, c in adj[j]:
                    for n, val in cnt.items():
                        ndp[i][n + c] += val
            dp = ndp
        dp_counts = Counter()
        for s, cnt in dp.items():
            if len(states[s][1]) == 1:  # connected
                for n, val in cnt.items():
                    dp_counts[n] += val
        brute = Counter()
        cells = [(r, c) for c in range(k) for r in range(w)]
        for bits in range(1 << (w * k)):
            chosen = {cells[t] for t in range(w * k) if bits >> t & 1}
            if not any(c == 0 for _, c in chosen):
                continue
            if not any(c == k - 1 for _, c in chosen):
                continue
            start = next(iter(chosen))
            seen, stack = {start}, [start]
            while stack:
                r, c = stack.pop()
                for nb in [(r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)]:
                    if nb in chosen and nb not in seen:
                        seen.add(nb)
                        stack.append(nb)
            if seen == chosen:
                brute[len(chosen)] += 1
        assert dp_counts == brute, (w, k, dp_counts, brute)


def main():
    validate_dp()
    states, transitions = build(W)
    assert len(states) == 4139, len(states)
    assert len(transitions) == 169115, len(transitions)

    rows = np.array([t[0] for t in transitions])
    cols = np.array([t[1] for t in transitions])
    cells = np.array([t[2] for t in transitions])
    weights = (Z_NUM / Z_DEN) ** cells

    # Left Perron vector of M by power iteration (float; search only).
    v = np.ones(len(states))
    for _ in range(300):
        v = np.bincount(cols, weights=weights * v[rows],
                        minlength=len(states))
        v /= v.max()
    assert v.min() > 0
    vint = [int(np.ceil(x * 10**9)) for x in v]
    assert min(vint) > 0

    # Exact verification of sum_i M[i][j] v[i] >= v[j] for all j,
    # multiplied through by 167^7 to stay in integers:
    # sum_i 50^c 167^(7-c) v[i] >= 167^7 v[j].
    coef = [Z_NUM**c * Z_DEN**(W - c) for c in range(W + 1)]
    lhs = [0] * len(states)
    for i, j, c in transitions:
        lhs[j] += coef[c] * vint[i]
    scale = Z_DEN**W
    worst = min(lhs[j] / (scale * vint[j]) for j in range(len(states)))
    assert all(lhs[j] >= scale * vint[j] for j in range(len(states)))
    print(f"states={len(states)} transitions={len(transitions)} "
          f"min exact ratio (M^T v)_j / v_j = {worst:.6f} >= 1")
    print("lambda >= 167/50 = 3.34 (computed); "
          "lambda <= 4.5238 (cited from brief, Bui 2026); non-progress")
    print(json.dumps({"interval": ["167/50", "22619/5000"]}))


if __name__ == "__main__":
    main()
