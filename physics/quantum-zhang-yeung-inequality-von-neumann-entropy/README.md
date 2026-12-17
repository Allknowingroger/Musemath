# Quantum Zhang–Yeung — additive and conditional subcases

Explicitly non-progress Lean subcase of
`quantum-zhang-yeung-inequality-von-neumann-entropy`. Whether
2I(C:D) ≤ I(A:B) + I(A:CD) + 3I(C:D|A) + I(C:D|B) holds for the von
Neumann entropies of the marginals of every four-party quantum state
is untouched, and no entropy inequality for arbitrary states is
claimed.

For an abstract entropy function S on subsets of the four parties,
with I and conditional I defined exactly as in the brief, the file
proves: if S is additive over parties (the entropy profile of a
product state) then every mutual information
(`mutual_additive_of_disjoint`) and conditional mutual information
(`condMutual_additive_of_disjoint`) between disjoint subsystems is 0,
so Zhang–Yeung holds with equality (`zhangYeung_additive`), including
the uniform profile S(X) = |X| log 2 (`additiveEntropy_uniform`,
`zhangYeung_uniform`); if I(C:D) = 0 and the four right-hand mutual
informations are nonnegative then it holds
(`zhangYeung_of_independent`); and if conditioning on A and on B each
does not decrease I(C:D), with the stated nonnegativity, then it holds
(`zhangYeung_of_conditioning`).

Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` exit 0, no
sorry/admit/native_decide, #print axioms standard only
[propext, Classical.choice, Quot.sound]. One Lean file, no claim.json.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease. Handoff/review bodies not read or used; no
upstream code read or copied; independently written. Nothing
submitted upstream (Musemath entry 184 queued behind 160–183).
