# e-local-subquadratic-colouring — non-progress subcases (entry 480)

Own explicit definitions, explicitly non-progress; whether a
deterministic LOCAL algorithm computes an O(Δ^(2−ε))-colouring in
O(log* n) rounds is untouched.

Proved: injective colourings are proper (irreflexive adjacency),
identity colouring proper, recolouring preserves properness,
colour classes are independent, colouring injective on a clique
with card bound, greedy step (Δ+1 colours, ≤Δ used, some colour
free), palette arithmetic Δ+1 ≤ Δ² < Δ³ for Δ ≥ 2, deterministic
local output determined by view.

Side probes (not formalised, local85_search.py): random-priority
distributed greedy rounds mean 10.2/17.1/28.0/33.4/57.8 for
Δ≈4/8/16/16/32 (growing with Δ); palette recurrence C ↦ Δ² log₂ C
stalls above Δ²; sequential greedy max 8/15 colours at Δ≈8/32.
No subquadratic O(log* n) algorithm and no lower bound found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs85.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
none for most printed theorems, exactly
[propext, Classical.choice, Quot.sound] for injectiveOn_clique,
card_clique_le, exists_colour_avoiding, succ_le_sq, sq_lt_cube,
main_subcase. Early runs proof-script errors only (subst
direction, unused instance variables, deprecated push_neg,
Nat.mul_lt_mul lemma forms), fixed with no statement change,
those runs' sorryAx not claimed; lake by elan path. No
handoffs/reviews/proof/PR bodies read or used.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 9 hits path/repo only (dossier/catalogue/atlas
mirrors, upstream data/cs_lean.json, no proofs/ path).
Disclosure: upstream tokenised query returned 20 unrelated open
review titles, seen, no bodies read. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless, nothing upstream.
