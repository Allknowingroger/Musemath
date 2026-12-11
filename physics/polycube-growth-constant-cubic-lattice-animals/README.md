# Polycube growth constant: lambda_3 > 6.8026

Claim: `6.8026 <= lambda_3 <= 9.3835`, where lambda_3 = lim A_3(n)^(1/n)
and A_3(n) is the number of fixed polycubes of n cells in Z^3.
The upper end is the refereed Barequet-Shalah bound lambda_3 <= 9.3835
(Algorithmica 84, 2022), allowed as the other end by the problem
statement. The lower end improves the brief's progress threshold
6.5542; the argument and its provenance are below.

## Overlap concatenation

Order the cells of Z^3 lexicographically (by x, then y, then z); this
order is translation invariant. For a polycube P write a(P) for its
largest cell and b(P) for its smallest cell.

Lemma: A_3(m)^2 <= A_3(2m-1) for every m >= 1.

Proof. Given two fixed polycubes P1, P2 of m cells, translate P1 so
a(P1) is the origin and P2 so b(P2) is the origin, and take the union
U. Every cell of P1 is <= origin and every cell of P2 is >= origin, so
P1 and P2 meet only at the origin; U is connected (both parts contain
the origin) and has 2m-1 cells. The map (P1, P2) -> U (up to
translation) is injective: in U, exactly m cells are <= origin (those
of P1) and exactly m cells are >= origin (those of P2), so the origin
is the m-th cell of U in lexicographic order, which is determined by
the translation class of U; then P1 = {cells of U <= origin} and
P2 = {cells of U >= origin}. Hence there are at least A_3(m)^2
translation classes of (2m-1)-cell polycubes. QED.

This is method [O1] of Barequet, Ben-Shachar and Osegueda,
"Applications of Concatenation Arguments to Polyominoes and
Polycubes", EuroCG 2020 (extended abstract; their Table 1 records
6.652636 for d=3 from A_3(19), which the brief's threshold missed).

Iterating the lemma with sizes m, 2m-1, 4m-3, ... gives
A_3(m)^(2^k) <= A_3(2^k (m-1) + 1) for all k. Taking
(2^k (m-1) + 1)-th roots and letting k -> infinity, using
lambda_3 = lim A_3(n)^(1/n), gives

  lambda_3 >= A_3(m)^(1/(m-1))   for every m >= 2.

## The count used, and a fallback

The claimed lower end uses m = 22 and the count
A_3(22) = 306405169166373418 (P. Thompson, 2024, as listed in OEIS
A001931; this is the same count the problem brief uses to derive its
6.55419 threshold via Klarner's identity, and it is not refereed).
Exact integer arithmetic in run.py verifies
(68026/10000)^21 < A_3(22), so lambda_3 > 6.8026
(in fact A_3(22)^(1/21) = 6.802691...).

Fallback: with the refereed count A_3(19) = 651459315795897
(Luther and Mertens), the same argument gives
lambda_3 >= A_3(19)^(1/18) = 6.652635..., and run.py also verifies
(66526/10000)^18 < A_3(19). So lambda_3 > 6.6526 stands even if the
A_3(22) count is not accepted; either value beats the brief's
6.5542 progress threshold.

## Verification

run.py uses only exact integer/rational arithmetic (fractions.Fraction)
and prints {"interval": ["6.8026", "9.3835"]}. It does not recount
polycubes; the counts above are cited inputs, as the brief permits
("cited counts the reviewers accept"), with provenance stated.
