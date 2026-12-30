# shellsort-worst-case-pratt — subcases (entry 462, non-progress)

Stated problem (CS, Lean-check): Shellsort with a strictly
decreasing gap sequence ending in 1 (may depend on n); Pratt's
steps 2^a 3^b give worst case Theta(n (log n)^2), every choice
needs Omega(n (log n / log log n)^2). Is there a choice with worst
case o(n (log n)^2)? The Lean file uses its own explicit
definitions (HSorted, PairwiseSorted, abstract Run, IsPratt) and is
not claimed as a proof of the posed target; the question is
untouched.

Genuine attempt (double thinking time, usage 0% at dispatch,
resets 5 Jan 18:18 GMT): scout 8 sequential desk batches a-h
(databases, security, parallel, online, robotics, vision, networks,
data; Lean-check), statement lines only via allowlist extraction,
lease IDs saved immediately (leasescs67.log). a/b/e/f/g two
nothing_matches each; c dealt e-pm-nc, e-ccv-nc then two
held_elsewhere; d dealt atsp-subtour-factor-two (done CS63,
skipped) then two held_elsewhere; h dealt 8 (planar treewidth,
exact matching, triangle detection, MSA sum-of-pairs, polytestable
hereditary, shellsort, P-matrix LCP). 9 non-chosen scout leases
released ok=True. Chosen shellsort-worst-case-pratt kept on dealt
lease acb97229, ID matched character-for-character, othersWorking
0, points 65, PLAN #3357699, result #3357848, working lease
released ok=True (10 releases ok=True total).

GitHub search (all of GitHub, exact ID/title, metadata only):
upstream exact-ID 0 PRs/issues, all-GitHub exact-ID 0, exact-title
0, repositories 0; code search 9 hits, path/repo only (dossier
mirror, upstream data/cs_lean.json, catalogue/atlas/data mirrors,
no proofs/ or statements/ path). Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read,
nothing copied.

Search (side probes, shell67_search.py): exact worst-case
comparisons over all permutations n=4..9: Pratt 7,12,17,24,31,39,
worse than Ciura (6,11,14,19,26,32) and Hibbard (7,10,15,20,24,31)
at every n>=5. Hill-climbing adversarial permutations n=100/200:
best found Pratt 1651/4270 comparisons (ratio to n(log2 n)^2
0.374/0.365) vs Ciura 1059/2409 (0.240/0.206), Tokuda similar.
Disclosure: first long search run interrupted by a service restart
with no output captured, rerun bounded; best-gap-subset exact
search at n=9 timed out at 100s incomplete, not claimed. No
o(n (log n)^2) sequence or stronger lower bound found; small-n and
heuristic data only show Pratt is not constant-optimal.

Proved Lean subcases, explicitly non-progress: hsorted_mul
(h-sorted => k*h-sorted); pairwise_of_one_sorted;
one_sorted_of_pairwise; hsorted_of_pairwise;
run_append_one_sorted (abstract run ending in gap 1 ends pairwise
sorted); reverse_not_one_sorted (n>=2); pratt_examples
(1,2,3,4,6,8,9,12); coprime_pow_two_pow_three;
pratt_exponents_lt (Pratt gap < n has exponents < n, crude);
main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs67.txt), no
sorry/admit/native_decide, no linter warnings final, axioms
[propext, Quot.sound] hsorted_mul/pairwise/one_sorted/run/reverse,
[propext] pratt_examples, [propext, Classical.choice, Quot.sound]
coprime/pratt_exponents/main; early runs proof-script errors only
(mul_lt_mul_right form, lt_pow_self form), fixed, sorryAx not
claimed; lake by elan path. No handoffs read/used.

Entry 462 QUEUED behind 461, no posting/card attempted; nothing
upstream. Next entry 463. Skip shellsort-worst-case-pratt as fresh
attempt without a new gap-sequence upper bound or lower-bound
method.
