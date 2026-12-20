# oeis-a338094.R1.H2 — SUBCASES (non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 300 < n → ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧
  x + y = 2 ^ k ∧ 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

This is **not a proof of H2** and is explicitly non-progress
towards it. `A338094Subcase.lean` proves only:

1. Two infinite structural families, each with arbitrarily large
   `n > 300`:
   - `family_one`: for `k ≥ 5` and any `t`,
     `n = 2 ^ (2 * k - 1) + 2 * t * (t + 1)` works with
     `x = 0`, `y = 2 ^ k`, `z = 0`, `w = 2 * t + 1`;
   - `family_two`: for `j ≥ 5` and any `t`,
     `n = (2 ^ j) ^ 2 + 2 * t * (t + 1)` works with
     `x = y = 2 ^ j`, `z = 0`, `w = 2 * t + 1`, `k = j + 1`.
2. The finite range `300 < n ≤ 20000`, by a 19700-entry witness
   certificate table `(n, x, y, z, w, k)` in ten chunks, each
   chunk kernel-checked (`decide`) for entry validity and for
   coverage of its interval (`List.range'`).

Values `n > 20000` outside the two families are not covered;
the full H2 is untouched. Definitions are standard; no custom
definitions besides H2 itself (the local abbreviation `P` is the
H2 conclusion). No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~2m34s; checker-output-18.txt in the
loop workspace), axioms [propext, Classical.choice, Quot.sound]
for `family_one`/`family_two`, [propext, Quot.sound] for
`finite_range`/`H2_subcase`, [propext] for `table1_check`, none
for `table1_cov`. Disclosures: table `decide` checks use raised
`maxRecDepth`; two earlier compile attempts failed on
proof-script errors only (And-associativity projections,
`List.mem_range'` form, doc-comment/`set_option` placement,
`maxRecDepth`), no statement change; one unused-variable linter
warning remains. Scouting disclosure: eight
step-deal batches (a–h, statement lines only, programmatically
filtered; JSONDecodeError deals c2, e10, e11, f2, f3, h3, h11;
one scout release ok=None at g10, others ok=True; no
proof/PR/reduction/handoff bodies read). Prior candidate
oeis-a387197.R2.H2 returned `not_found_or_solved` on explicit
lease and was skipped. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies not read or used; independently written,
no upstream code read/copied; no Builds-on. Nothing submitted
upstream (no fork exists); Musemath entry 206, queued behind
entries 203, 204 and 205.
