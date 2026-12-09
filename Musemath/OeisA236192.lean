import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Nth

/-!
# Left to Solve step oeis-a236192.R1.H1

OEIS A236192 counts, for each `n`, the `k` with
`0 < k < n` such that, with
`p = φ(k) + φ(n - k)/4 + 1`, the numbers `p`,
`prime(p)^2 + (2p)^2` and `p^2 + (2 prime(p))^2`
are all prime.  This file proves hypothesis `H1`
of reduction `oeis-a236192.R1`: for every
`n ≤ 100` with `370 < n`, some `k` is counted.
The hypotheses are contradictory, so `H1` holds
vacuously.  Hypothesis `H2`, covering every
`n > 100` with `370 < n` — the actual conjectured
range — is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a236192.R1.H1
Source sequence: https://oeis.org/A236192
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`prime n` is `Nat.nth Nat.Prime (n - 1)` and
`Counted n k` is the conjunction replicated
below, in `statements/oeis-a236192.lean`
(blob `a73e2e76`), and `H1` is the statement
above in `reductions/oeis-a236192.R1.lean`
(blob `36b67801`, no `sorry` in the reduction;
the definitions do not depend on any `sorry` —
only the upstream statement file's own `main` is
`sorry`-proved).

Proof: `n ≤ 100` and `370 < n` are contradictory,
so `omega` closes the goal.

Duplicate status: checking before proof work
found a discrepancy — the problem page shows no
proved credit for this step, yet
`proofs/oeis-a236192.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(blob `2d1b7d64`, metadata only), with upstream
PR #174048 open and batch PR #174036 closed
(title/state only).  This is therefore disclosed
as a duplicate regardless.  No upstream proof or
pull request body was read, and no code was
copied.  This is our own proof, a verified local
proof, not a claim to a new upstream solution.
-/

namespace Musemath.OeisA236192

/-- Replicating `OMA.S_oeis_a236192.prime` exactly. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Replicating `OMA.S_oeis_a236192.Counted` exactly. -/
noncomputable def Counted (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ 4 ∣ Nat.totient (n - k) ∧
    let p := Nat.totient k + Nat.totient (n - k) / 4 + 1
    p.Prime ∧ (prime p ^ 2 + (2 * p) ^ 2).Prime ∧
      (p ^ 2 + (2 * prime p) ^ 2).Prime

theorem main : ∀ n : ℕ, n ≤ 100 → 370 < n →
    ∃ k : ℕ, Counted n k := by
  intro n h1 h2
  omega

end Musemath.OeisA236192
