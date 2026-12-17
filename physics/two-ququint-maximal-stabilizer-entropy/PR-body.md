Physics result: two-ququint-maximal-stabilizer-entropy

Explicitly non-progress Lean subcase. With omega = e^{2 pi i/5},
Weyl expectations A_{u,v} and stabilizer purity
P(psi) = (1/25) sum_{u,v} |A_{u,v}|^4 defined exactly as in the
brief: the u=v=0 expectation of a normalized state equals 1, hence
P(psi) >= 1/25 for every normalized psi (strictly weaker than the
brief's 49/625) and the order-two stabilizer Renyi entropy is at
most log 25. A computational basis state has Weyl expectations
omega^{v.a} for u=0 and 0 otherwise, purity exactly 1, entropy 0.
Whether P(psi) >= 49/625 for all normalized psi is untouched.

Lean v4.33.1 / Mathlib v4.33.1 pinned, lake env lean exit 0, no
sorry/admit/native_decide, #print axioms standard only
[propext, Classical.choice, Quot.sound]. One Lean file, no claim.json.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease. Handoff/review bodies not read or used; no
upstream code read or copied; independently written. Nothing
submitted upstream from this iteration .

Prepared only — not submitted upstream.
