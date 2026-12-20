# oeis-a308566.R1.H2 — SUBCASES (non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 200 < n → (0 < n → ∃ w x y z : ℕ,
  w ^ 2 + x * (x + 1) + 4 ^ y * 5 ^ z = n)

This is **not a proof of H2** and is explicitly non-progress
towards it. `A308566Subcase.lean` proves only:

1. Infinite structural families, each with arbitrarily large
   `n > 200`:
   - `family_square`: for `t ≥ 15`, `n = t ^ 2 + 1` works with
     `w = t`, `x = y = z = 0`;
   - `family_pronic`: for `x ≥ 14`, `n = x * (x + 1) + 1`
     works with `w = y = z = 0`;
   - `family_mixed`: for `t ≥ 11`,
     `n = t ^ 2 + t * (t + 1) + 1` works with `w = x = t`,
     `y = z = 0`.
2. The finite range `200 < n ≤ 20000`, by a 19800-entry witness
   certificate table `(n, w, x, y, z)` in ten chunks, each
   chunk kernel-checked (`decide`) for entry validity and for
   coverage of its interval (`List.range'`).

Values `n > 20000` outside the families are not covered; the
full H2 is untouched. Definitions are standard; no custom
definitions besides H2 itself (the local abbreviation `P` is the
H2 conclusion). No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~3m02s; checker-output-19.txt in
the loop workspace), axioms [propext, Classical.choice,
Quot.sound] for the three families, [propext, Quot.sound] for
`finite_range`/`H2_subcase`, [propext] for `table1_check`,
none for `table1_cov`. Disclosures: table `decide` checks use
raised `maxRecDepth`; one unused-variable linter warning. Scouting disclosure:
stored iteration-18 candidate metadata reused first, then six
fresh step-deal batches (a–f, statement lines only,
programmatically filtered; JSONDecodeError deals a10, b8, d9,
f11, f13; all scout releases ok=True; no
proof/PR/reduction/handoff bodies read). A bounded audit of
mse-4887134.R2.H1.R1.H1 (semiprime pseudoprime form) found no
elementary full proof and it was not taken; a Pollard–Rho
counterexample search was stopped incomplete and nothing from
it is claimed. Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0 at lease). Handoff/review
bodies not read or used; independently written, no upstream
code read/copied; no Builds-on. Nothing submitted upstream
(no fork exists); Musemath entry 207, queued behind entries
203, 204, 205 and 206.
