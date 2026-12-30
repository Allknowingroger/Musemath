# b2-tcs-6728 — non-progress subcases (entry 506)

Own explicit definitions, explicitly non-progress; computing the
chromatic number in `2^n` time and polynomial space is untouched.
No algorithm, running-time bound or space bound is given.

Proved: colour classes of a proper colouring are independent sets
(`independent_fibre`), subsets of independent sets are independent,
a clique forces that many colours (`card_clique_le`), and if every
independent set has at most `a` vertices then a proper colouring
with colour type `C` forces `n ≤ |C| * a` (`card_le_mul_of_proper`).
The identity colouring is proper for irreflexive adjacency, so `n`
colours always suffice. There are exactly `2^n` vertex subsets
(`card_finset_eq`, the subset-DP state count), at most `k^n`
colourings with `k` colours, and at most `2^n` independent sets.
The edgeless graph admits every colouring; on the complete graph
proper colourings are exactly the injective ones. A `b`-bit summary
distinguishes at most `2^b` values. The triangle is not
2-colourable. `main_subcase` combines the clique bound, the
`n ≤ |C| * a` bound and the subset count.

Side probes (not formalised, chromatic111_search.py): exact
chromatic numbers by subset DP over independent sets on random
graphs (20 trials each: mean χ 2.75/2.95/3.10 at n = 8/10/12,
mean independent-set counts 58.3/125.0/314.1 against 256/1024/4096
subsets); inclusion–exclusion colouring counts
`P_G(k) = ∑_{A ⊆ E} (-1)^|A| k^{components(A)}` matched brute
force on 40 random 7-vertex graphs for k = 0..4 (0 mismatches),
but that sum runs over edge subsets, not `2^n` vertex subsets;
subset tables at n = 30 already need 8 GiB at 8 bytes per subset,
the space obstruction. Petersen χ = 3, C9 χ = 3, K8 χ = 8 sanity
checks. Disclosure: a first larger probe run (n up to 16, naive
DP transitions) timed out at 280 s with no output and was replaced
by the bounded version above. No `2^n`-time polynomial-space
algorithm and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (1 non-matching tokenised result counted only, title not
printed), all-GitHub exact-ID 0, exact-title 0, repositories 0,
code 9 hits path/repo only (dossier/data/atlas mirrors), no
`proofs/` path (no bodies read, nothing used or copied). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless. Nothing upstream.
