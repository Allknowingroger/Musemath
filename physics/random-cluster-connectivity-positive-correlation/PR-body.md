# Physics result: random-cluster-connectivity-positive-correlation

**Explicitly non-progress.** Exact Lean subcase only; the general
question (every finite graph, `0 < q < 1`) is untouched.

For the 4-cycle `a-b-c-d-a` with arbitrary positive activities
`z₀, z₁, z₂, z₃` (edges `ab, bc, cd, da`), all sixteen edge subsets
are summed explicitly with weight `q ^ k(A) ∏_{e∈A} z_e`,
`k(A) = max 1 (4 - |A|)`. The exact difference is
`Z(B_ab ∩ B_cd) Z − Z(B_ab) Z(B_cd)
 = q³ z₁ z₃ (q²z₀z₂ + q²z₀ + q²z₂ + qz₀z₁z₂ + qz₀z₁ + qz₀z₂z₃
   + qz₀z₂ + qz₀z₃ + qz₁z₂ + qz₂z₃ + tail) > 0`
for every `q > 0` (in particular `0 < q < 1`), where `tail` is the
sum of the five activity monomials of degree at least three. Hence
strict positive correlation on the 4-cycle.

- File: `RandomClusterC4.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Disclosure: refined BMV returned held_elsewhere at scout and was
not leased in this iteration.

Prepared only — not submitted upstream.
