#!/usr/bin/env python3
"""Exhaustive verification, for every dimension n <= 6, that every
and-net with an attractive cycle has a local negative cycle.

An and-net is encoded by a[i][j] in {-1,0,+1}: f_i(x) = 1 iff every
literal is satisfied (a[i][j]=+1 needs x_j=1, a[i][j]=-1 needs x_j=0,
a[i][j]=0 is absent).  An attractive cycle is a cycle
x^0 -> x^1 -> ... -> x^(L-1) -> x^0 (L >= 2) with f(x^t) = x^(t+1);
consecutive states then automatically differ in exactly one
coordinate, which is the definition in the brief.

Completeness of the enumeration.  Suppose some and-net in dimension
n <= 6 had an attractive cycle and no local negative cycle in any
local graph G(f)(x).  Rotate its attractive cycle so it starts at its
numerically smallest state s; every other state on it is > s, and
consecutive states differ in one coordinate.  The DFS below enumerates
exactly such paths (all directions), pruning a path only when some row
i has no coefficient row left consistent with the transitions seen so
far -- the true row i is always consistent, so the true cycle is never
pruned.  At each closure (a complete cycle) a SAT instance over the
Boolean variables pos[i][j] = [a[i][j]=+1], neg[i][j] = [a[i][j]=-1]
encodes: not both signs; f(x^t) = x^(t+1) for every t (target bit 1
forbids the opposite sign in each column; target bit 0 is the clause
that some literal is violated at x^t).  Lazy blocking clauses are then
added: whenever a satisfying assignment yields an and-net whose local
graph at some state x contains a negative directed cycle, the clause
negating "all those arcs are present at x" is added (arc u->v of sign
sigma is present at x iff a[v][u] = sigma and no other literal of row v
is violated at x).  Each blocking clause excludes only and-nets that
do have a local negative cycle, so a hypothetical counterexample
satisfies every clause ever added.  The DPLL solver below is exact
(unit propagation + exhaustive branching); UNSAT at every closure
therefore proves no counterexample exists in dimension n.  This is
run for n = 1..6; the printed interval [6, 6] is the largest dimension
certified by this run (all smaller dimensions included), not a claim
that dimension 7 fails.

Exact integer/Boolean arithmetic only; no floating point.
"""
import itertools
import json
import sys
import time

sys.setrecursionlimit(10000)


def dpll(clauses, nvars, deadline):
    """Exact DPLL. Returns (True, assignment) / (False, None) /
    (None, None) on timeout. Variables are 1-indexed."""
    assign = [None] * (nvars + 1)

    def unit_propagate(trail):
        changed = True
        while changed:
            changed = False
            for cl in clauses:
                sat = False
                un = []
                for lit in cl:
                    val = assign[abs(lit)]
                    if val is None:
                        un.append(lit)
                    elif val == (lit > 0):
                        sat = True
                        break
                if sat:
                    continue
                if not un:
                    return False
                if len(un) == 1:
                    lit = un[0]
                    assign[abs(lit)] = lit > 0
                    trail.append(abs(lit))
                    changed = True
        return True

    def solve():
        if time.time() > deadline:
            raise TimeoutError
        trail = []
        if not unit_propagate(trail):
            for v in trail:
                assign[v] = None
            return False
        var = None
        for cl in clauses:
            if any(assign[abs(l)] is not None and assign[abs(l)] == (l > 0)
                   for l in cl):
                continue
            for l in cl:
                if assign[abs(l)] is None:
                    var = abs(l)
                    break
            if var is not None:
                break
        if var is None:
            return True
        for val in (False, True):
            assign[var] = val
            if solve():
                return True
            assign[var] = None
        for v in trail:
            assign[v] = None
        return False

    try:
        ok = solve()
    except TimeoutError:
        return None, None
    return ok, (assign[:] if ok else None)


def f_val(a, x, n):
    y = 0
    for i in range(n):
        ok = 1
        for j in range(n):
            c = a[i][j]
            if c == 1 and not (x >> j & 1):
                ok = 0
                break
            if c == -1 and (x >> j & 1):
                ok = 0
                break
        if ok:
            y |= 1 << i
    return y


def local_arcs(a, x, n):
    """Arcs (u, v, p) of G(f)(x); p=1 iff the arc is negative.
    u -> v is present iff a[v][u] != 0 and every other literal of
    row v is satisfied at x."""
    arcs = []
    for v in range(n):
        for u in range(n):
            c = a[v][u]
            if c == 0:
                continue
            ok = True
            for k in range(n):
                if k == u:
                    continue
                cc = a[v][k]
                if cc == 1 and not (x >> k & 1):
                    ok = False
                    break
                if cc == -1 and (x >> k & 1):
                    ok = False
                    break
            if ok:
                arcs.append((u, v, 1 if c == -1 else 0))
    return arcs


def neg_witness(a, n):
    """A negative directed cycle in some G(f)(x), as (x, arc list),
    or (None, None).  Simple cycles are enumerated from their smallest
    vertex; an odd-parity closed walk contains an odd simple cycle."""
    for x in range(1 << n):
        adj = [[] for _ in range(n)]
        for u, v, p in local_arcs(a, x, n):
            adj[u].append((v, p))

        def dfs(start, u, par, path, visited):
            for v, p in adj[u]:
                np_ = par ^ p
                if v == start and np_ == 1:
                    return path + [(u, v, p)]
                if v > start and v not in visited:
                    r = dfs(start, v, np_, path + [(u, v, p)],
                            visited | {v})
                    if r:
                        return r
            return None

        for s in range(n):
            r = dfs(s, s, 0, [], {s})
            if r:
                return x, r
    return None, None


def closure_unsat(n, states, deadline):
    """Prove no and-net has f(states[t]) = states[t+1] for all t and
    no local negative cycle.  Returns True iff UNSAT is proved."""
    L = len(states)

    def pos(i, j):
        return 1 + 2 * (i * n + j)

    def neg(i, j):
        return 2 + 2 * (i * n + j)

    clauses = []
    for i in range(n):
        for j in range(n):
            clauses.append([-pos(i, j), -neg(i, j)])
    for t in range(L):
        xt = states[t]
        yt = states[(t + 1) % L]
        for i in range(n):
            if yt >> i & 1:
                for j in range(n):
                    clauses.append([-neg(i, j)] if (xt >> j & 1)
                                   else [-pos(i, j)])
            else:
                clauses.append([pos(i, j) if not (xt >> j & 1)
                                else neg(i, j) for j in range(n)])
    while True:
        ok, assign = dpll(clauses, 2 * n * n, deadline)
        if ok is None:
            raise TimeoutError("SAT timeout")
        if not ok:
            return True
        a = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if assign[pos(i, j)]:
                    a[i][j] = 1
                elif assign[neg(i, j)]:
                    a[i][j] = -1
        assert all(f_val(a, states[t], n) == states[(t + 1) % L]
                   for t in range(L))
        x, cyc = neg_witness(a, n)
        if x is None:
            # A genuine counterexample: fail loudly rather than claim.
            raise AssertionError(f"counterexample found: n={n} a={a} "
                                 f"cycle={states}")
        cl = []
        for (u, v, p) in cyc:
            cl.append(-neg(v, u) if p else -pos(v, u))
            for k in range(n):
                if k != u:
                    cl.append(pos(v, k) if not (x >> k & 1) else neg(v, k))
        clauses.append(sorted(set(cl), key=abs))


def exhaustive(n, deadline):
    rowtypes = list(itertools.product([-1, 0, 1], repeat=n))
    # masks[i][x][val]: bitmask of coefficient rows r with row value
    # val at state x (the value is the same for every row index i;
    # the i dimension is kept only for readability of the DFS).
    masks = [[[0, 0] for _ in range(1 << n)] for _ in range(n)]
    for ri, row in enumerate(rowtypes):
        for x in range(1 << n):
            val = 1
            for j in range(n):
                if row[j] == 1 and not (x >> j & 1):
                    val = 0
                    break
                if row[j] == -1 and (x >> j & 1):
                    val = 0
                    break
            for i in range(n):
                masks[i][x][val] |= 1 << ri
    full = (1 << len(rowtypes)) - 1
    nodes = closures = 0
    for s in range(1 << n):
        stack = [(s, (s,), 1 << s, tuple([full] * n))]
        while stack:
            x, path, vis, opts = stack.pop()
            nodes += 1
            for i in range(n):
                y = x ^ (1 << i)
                if y == s:
                    if len(path) < 2:
                        continue
                    o2 = tuple(opts[k] & masks[k][x][s >> k & 1]
                               for k in range(n))
                    if any(o == 0 for o in o2):
                        continue
                    closures += 1
                    assert closure_unsat(n, path, deadline)
                elif y > s and not (vis >> y & 1):
                    o2 = tuple(opts[k] & masks[k][x][y >> k & 1]
                               for k in range(n))
                    if any(o == 0 for o in o2):
                        continue
                    stack.append((y, path + (y,), vis | 1 << y, o2))
    return nodes, closures


def main():
    deadline = time.time() + 540
    for n in range(1, 7):
        nodes, closures = exhaustive(n, deadline)
        print(f"n={n}: exhaustive, DFS nodes={nodes}, "
              f"cycle closures proved UNSAT={closures}")
    print(json.dumps({"interval": ["6", "6"]}))


if __name__ == "__main__":
    main()
