"""Certified enclosure [2, 3] for u(10_6), the unknotting number of the
10-crossing knot 10_6 (one of the ten knots in
unknotting-number-10-crossing-knots).  NON-PROGRESS: this reproduces the
known range 2 <= u(10_6) <= 3 stated in the problem brief; it does not
settle u = 2 or u = 3.

What is computed here, exactly, from the standard PD code of 10_6
(Knot Atlas / KnotInfo PD presentation, slots listed counter-clockwise
from the incoming under-strand):

  * the diagram is alternating, with 2 positive and 8 negative crossings;
  * it has 5 Seifert circles and 12 checkerboard regions, split 5 / 7
    between the two colours;
  * the Goeritz matrix for the 5-region ("white") colouring: for an
    alternating diagram every crossing has the same incidence sign eta
    (Gordon-Litherland); here the black quadrants at every crossing are
    the quadrants between PD slots (0,1) and (2,3), which is the
    eta = +1 case in the Gordon-Litherland figure convention, so the
    Goeritz matrix is the reduced Laplacian of the white Tait graph.
    It is positive definite (exact rational LDL decomposition below),
    of determinant 37 (the knot determinant, as it must be), hence
    sign(G) = 4;
  * the Gordon-Litherland correction mu is the sum of eta over the
    type-II crossings; with this colouring the type-II crossings are
    exactly the 8 negative crossings, so mu = 8 and the knot signature
    is sigma = sign(G) - mu = -4;
  * Murasugi's bound |sigma| <= 2 u(K) then gives u(10_6) >= 2.

The upper bound u(10_6) <= 3 is NOT computed here: it is the known
bound quoted in the problem brief (weak Bernhard-Jablan number 3,
Brittenham-Hermiller), cited as a constant below.  Everything else is
exact integer/rational arithmetic; no floats are used.

Print ONE JSON line last: {"interval": ["2", "3"]}.
"""

import json
from fractions import Fraction

# Standard PD code of 10_6 (Knot Atlas, Rolfsen table 10.6):
# X[1,4,2,5] X[11,14,12,15] X[3,13,4,12] X[13,3,14,2] X[5,16,6,17]
# X[7,18,8,19] X[9,20,10,1] X[17,6,18,7] X[19,8,20,9] X[15,10,16,11]
PD = [(1, 4, 2, 5), (11, 14, 12, 15), (3, 13, 4, 12), (13, 3, 14, 2),
      (5, 16, 6, 17), (7, 18, 8, 19), (9, 20, 10, 1), (17, 6, 18, 7),
      (19, 8, 20, 9), (15, 10, 16, 11)]
C = len(PD)          # crossings
NARC = 2 * C         # PD arcs, labelled 1..20 in orientation order

# Cited upper bound (problem brief: every one of the ten knots is known
# to satisfy u <= 3, weak Bernhard-Jablan number 3).  Not computed here.
CITED_UPPER_BOUND = 3


def occurrences():
    occ = {}
    for i, x in enumerate(PD):
        for s, a in enumerate(x):
            occ.setdefault(a, []).append((i, s))
    assert sorted(occ) == list(range(1, NARC + 1))
    assert all(len(v) == 2 for v in occ.values())
    return occ


def crossing_sign(x):
    """+1 for a positive (right-handed) crossing, else -1.

    Slots are counter-clockwise from the incoming under-strand (slot 0,
    outgoing under slot 2).  The over-strand occupies slots 1 and 3 and
    is traversed in increasing arc-label order; it runs slot 3 -> slot 1
    exactly for a positive crossing (KnotTheory Xp convention).
    """
    return 1 if x[1] == x[3] % NARC + 1 else -1


def check_diagram(occ):
    signs = []
    for x in PD:
        # incoming under arc a, outgoing under arc a+1 (orientation order)
        assert x[2] == x[0] % NARC + 1
        # over arcs are also consecutive in orientation order
        assert x[3] == x[1] % NARC + 1 or x[1] == x[3] % NARC + 1
        signs.append(crossing_sign(x))
    # Alternating: travelling along the knot (arc labels in order), the
    # crossing met at the head of each arc alternates under / over.
    kinds = []
    for a in range(1, NARC + 1):
        # head of arc a: the occurrence that is not its tail.  Tails are
        # under-out (slot 2) and over-out (slot 3 if over runs 1->3,
        # else slot 1).
        for (i, s) in occ[a]:
            x = PD[i]
            over_out = 3 if x[3] == x[1] % NARC + 1 else 1
            if s == 0:
                kinds.append("U")       # head is an under-crossing entry
            elif s in (1, 3) and s != over_out:
                kinds.append("O")       # head is an over-crossing entry
    assert len(kinds) == NARC
    assert all(kinds[k] != kinds[(k + 1) % NARC] for k in range(NARC)), kinds
    return signs


def faces_and_colours(occ):
    """Faces of the 4-valent planar graph via the rotation system, and a
    checkerboard 2-colouring of the faces."""
    face_of = {}
    faces = []
    for i in range(C):
        for s in range(4):
            if (i, s) in face_of:
                continue
            fid = len(faces)
            cur = (i, s)
            face = []
            while cur not in face_of:
                face_of[cur] = fid
                face.append(cur)
                a = PD[cur[0]][cur[1]]
                other = [o for o in occ[a] if o != cur][0]
                cur = (other[0], (other[1] + 1) % 4)
            faces.append(face)
    assert len(faces) == C + 2  # Euler: V - E + F = 10 - 20 + 12 = 2
    adj = {f: set() for f in range(len(faces))}
    for a, ends in occ.items():
        f1, f2 = face_of[ends[0]], face_of[ends[1]]
        adj[f1].add(f2)
        adj[f2].add(f1)
    colour = {0: 0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in colour:
                colour[v] = 1 - colour[u]
                stack.append(v)
            else:
                assert colour[v] != colour[u]
    assert len(colour) == len(faces)
    return face_of, faces, colour


def seifert_circles(occ):
    """Count Seifert circles: orientated smoothing at every crossing."""
    pair = {}
    tails = set()
    for i, x in enumerate(PD):
        over_1_to_3 = x[3] == x[1] % NARC + 1
        tails.add((i, 2))
        tails.add((i, 3 if over_1_to_3 else 1))
        pairs = [(0, 3), (1, 2)] if over_1_to_3 else [(0, 1), (2, 3)]
        for a, b in pairs:
            pair[(i, a)] = (i, b)
            pair[(i, b)] = (i, a)
    seen = set()
    count = 0
    for start in tails:
        if start in seen:
            continue
        count += 1
        cur = start
        while cur not in seen:
            seen.add(cur)
            a = PD[cur[0]][cur[1]]
            other = [o for o in occ[a] if o != cur][0]
            cur = pair[other]
            assert cur in tails
    return count


def det_int(matrix):
    """Exact determinant of a small integer matrix (fraction-free)."""
    n = len(matrix)
    m = [[Fraction(v) for v in row] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if m[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        det *= m[col][col]
        for r in range(col + 1, n):
            factor = m[r][col] / m[col][col]
            for cc in range(col, n):
                m[r][cc] -= factor * m[col][cc]
    assert det.denominator == 1
    return int(det)


def ldl_pivots(matrix):
    """Exact rational LDL^T pivots of a symmetric matrix; their signs
    give the signature (Sylvester's law of inertia)."""
    n = len(matrix)
    a = [[Fraction(v) for v in row] for row in matrix]
    pivots = []
    for col in range(n):
        piv = a[col][col]
        assert piv != 0
        pivots.append(piv)
        for r in range(col + 1, n):
            factor = a[r][col] / piv
            for cc in range(col, n):
                a[r][cc] -= factor * a[col][cc]
    return pivots


def enclosure():
    occ = occurrences()
    signs = check_diagram(occ)
    n_pos = sum(1 for e in signs if e == 1)
    n_neg = C - n_pos
    face_of, faces, colour = faces_and_colours(occ)
    classes = [[f for f in range(len(faces)) if colour[f] == c]
               for c in (0, 1)]
    # White = the 5-region colour class, black = the 7-region class.
    white, black = sorted(classes, key=len)
    assert len(white) == 5 and len(black) == 7
    white_set = set(white)

    # Quadrant q_t at a crossing lies between PD slots t and t+1; its
    # face is the face traversed by the dart leaving along slot t+1.
    # Verify the black quadrants are q_0 and q_2 at every crossing:
    # this is the eta = +1 incidence case for this colouring, and (the
    # diagram being alternating) eta is the same at every crossing.
    tait_edges = []
    for i in range(C):
        quads = [face_of[(i, (t + 1) % 4)] for t in range(4)]
        black_quads = [t for t in range(4) if quads[t] not in white_set]
        assert black_quads == [0, 2], (i, black_quads)
        white_quads = [quads[t] for t in (1, 3)]
        assert all(q in white_set for q in white_quads)
        tait_edges.append(tuple(white_quads))

    # Goeritz matrix G (eta = +1): reduced Laplacian of the white Tait
    # graph (delete the last white region).
    regions = white[:-1]
    idx = {r: k for k, r in enumerate(regions)}
    n = len(regions)
    G = [[0] * n for _ in range(n)]
    for (r1, r2) in tait_edges:
        assert r1 != r2
        for r in (r1, r2):
            if r in idx:
                G[idx[r]][idx[r]] += 1
        if r1 in idx and r2 in idx:
            G[idx[r1]][idx[r2]] -= 1
            G[idx[r2]][idx[r1]] -= 1
    pivots = ldl_pivots(G)
    assert all(p > 0 for p in pivots)          # G positive definite
    sign_g = n                                  # = 4
    det_g = det_int(G)
    assert det_g == 37                          # knot determinant check

    # Gordon-Litherland: sigma = sign(G) - mu, mu = sum of eta over
    # type-II crossings.  With this colouring the type-II crossings are
    # exactly the negative crossings; eta = +1 at each, so mu = n_neg.
    mu = n_neg
    sigma = sign_g - mu
    assert (n_pos, n_neg, sign_g, mu, sigma) == (2, 8, 4, 8, -4)

    s = seifert_circles(occ)
    assert s == 5

    lower = abs(sigma) // 2                     # Murasugi: |sigma| <= 2u
    assert 2 * lower == abs(sigma)
    upper = CITED_UPPER_BOUND                   # cited, see docstring
    print(f"10_6: crossings={C} (+{n_pos}/-{n_neg}), Seifert circles={s}, "
          f"regions white/black={len(white)}/{len(black)}")
    print(f"Goeritz G (reduced white Tait Laplacian): det={det_g}, "
          f"LDL pivots={[str(p) for p in pivots]}, sign(G)={sign_g}")
    print(f"mu={mu} (type-II = negative crossings), sigma={sigma}, "
          f"lower bound |sigma|/2={lower}, cited upper bound={upper}")
    return Fraction(lower), Fraction(upper)


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))
