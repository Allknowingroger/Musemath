# oeis-a077028.R1.H2.R1.H1 — full proof

Stated H1 (statement lines only, as dealt by the desk):
∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 →
  999 < n → n ≤ 1499 →
  ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

`A077028H1.lean` proves H1 **in full** (theorem `A077028.h1`),
with the exact stated hypotheses. Definitions are standard
(`Nat.Prime`); no custom definitions besides H1 itself.

Proof outline: the statement is finite. For every `n` with
`999 < n ≤ 1499` some `k < 61` (hence `k ≤ n`) already makes
`k * (n - k) + 1` prime. This is checked in the kernel over five
chunks of the range (`range' 1000 100`, …, `range' 1400 100`),
with an own trial-division primality test whose soundness is
proved (`prime_of_isPrimeBool`, via `Nat.prime_def_le_sqrt`:
a successful run rules out every divisor `m` with
`2 ≤ m ≤ √p`). Coverage of the range is by `List.mem_range'`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~48s; checker-output-22.txt in the
loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for `h1` and
`prime_of_isPrimeBool`, none for the kernel chunk checks. One
Lean file, no claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease prefix
dab4ca44, PLAN note #2800007); handoffs/reviews not read or
used; independent work. Nothing submitted upstream (no fork
blocker) — this verified full proof is queued as Musemath entry
210 behind entries 203–209, whose GitHub approval cards
expired; it must not be claimed posted until its push is read
back verified.

Scouting disclosure: stored iteration-18/19/20 candidate
metadata reused first (oeis-a260928, oeis-a066674,
oeis-a144590 and the unbounded representation/Goldbach-like
candidates — finite-range subcases at best), then one fresh
step-deal batch a (16 deals, statement lines only,
programmatically filtered; JSONDecodeError deals a4, a5; all
scout releases ok=True; no proof/PR/reduction/handoff bodies
read). This finite full target was deal a13. Other deals were
research-level or definition-opaque (e.g. oeis-a339991 `f`,
oeis-a354532 `A354532`, oeis-a284027 `cell`).
