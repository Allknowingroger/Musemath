import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a234808.R1.H2

OEIS A234808 counts, for each `n`, the integers `0 < k < n` such
that both `p = k + φ(n - k)` and `2n - p` are prime, where `φ` is
Euler's totient. It is conjectured that this count is positive
except for `n = 1` and `n = 8`. This file proves hypothesis `H2`
of reduction `oeis-a234808.R1`: neither `1` nor `8` admits such a
`k`. The complementary statement, that every other positive `n`
admits such a `k`, is the open core and is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a234808.R1.H2
Source sequence: https://oeis.org/A234808
Exact formal statement verified 2026-12-08 from
`reductions/oeis-a234808.R1.lean` (blob
`449cdf3d8a27f0f81b505bb2bca818dcd194d6cc`) and
`statements/oeis-a234808.lean` (blob
`7b16106acfa68f9cc2006b50cb2cf70f28abc84a`) in
`lefttosolve2/open-math-agents`. The definitions involved
(`Nat.totient`, `Nat.Prime`) do not depend on `sorry`; only the
statement file's `main` is `sorry`-proved upstream.

Proof idea: for `n = 1` the range `0 < k < 1` is empty. For
`n = 8` there are seven cases `k = 1, …, 7`; with
`φ(7), …, φ(1) = 6, 2, 4, 2, 2, 1, 1` the values of
`k + φ(8 - k)` are `7, 4, 7, 6, 7, 7, 8`, and in the cases where
that is prime (`k = 1, 3, 5, 6`) the complementary value
`16 - (k + φ(8 - k))` is `9`, which is not prime. Each concrete
case is closed by kernel `decide` (no `native_decide`).

Status note (2026-12-08): duplicate-disclosed. Checking before
proof work found the problem brief reporting this target already
solved by @faddat via `lefttosolve2/open-math-agents` PR #206751
(closed, merged 2026-12-06), and
`proofs/oeis-a234808.R1.H2.lean` is present on upstream main
(blob `cbe22627c6d0fda44673c4bd627ed1f68fc2b550`, metadata-only
code search). Two further pull requests for this target are open:
PR #205754 and batch PR #197957 (titles/state only). Disclosure:
the reduction file itself contains a lemma `h2_true : H2`; only
its declaration line and the `H1`/`H2` definitions were read, not
its proof. No upstream proof or pull request body was read or
copied; this is our own proof, a verified local proof, not a
claim to a new upstream solution.
-/

namespace Musemath.OeisA234808

/-- Hypothesis `H2` of reduction `oeis-a234808.R1`: neither `1`
nor `8` admits an integer `0 < k < n` with both
`k + φ(n - k)` and `2n - (k + φ(n - k))` prime. -/
theorem main : ∀ n : ℕ, (n = 1 ∨ n = 8) →
    (0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ (k + Nat.totient (n - k)).Prime ∧
      (2 * n - (k + Nat.totient (n - k))).Prime) := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk0, hk1, -⟩
    omega
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk0, hk8, hp, hq⟩
    interval_cases k <;> revert hp hq <;> decide

end Musemath.OeisA234808

#print axioms Musemath.OeisA234808.main
