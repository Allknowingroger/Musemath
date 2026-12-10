import OMAReductions.R_oeis_a186255_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a186255.R1.H1: hypothesis H1 of
-- reduction oeis-a186255.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a186255.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a186255.R1`: the finite range of the
-- conjecture that every zero `n > 2` of the
-- recurrence `u 1 = 1`,
-- `u n = |u (n - 1) - gcd (u (n - 1)) (3 * n - 1)|`
-- for `n ≥ 2` has `3 * n + 2` prime. Here
-- `2 < n ≤ 3000`; the open tail `H2`
-- (`n > 3000`) is not proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a186255.R1.H1
-- Source sequence: https://oeis.org/A186255
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `u` as above (with `u 0 = 1`),
-- `H1` the finite range and `H2` the tail
-- (statement `sorry` count 1, only statement
-- `main`; reductions `sorry` count 0).
--
-- Proof: a one-step recurrence `v` is proved
-- equal to `u`; kernel `decide` checks that
-- the only zeros of `v` up to `3000` are
-- `2, 5, 23, 89, 337, 1335`, and `3 * n + 2`
-- is prime at each zero above `2`
-- (`17, 71, 269, 1013, 4007`).
--
-- Duplicate status:
-- `proofs/oeis-a186255.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 1623 chars,
-- `sorry` count 0), and exact-title pull
-- request #212353 by @faddat is closed and
-- merged (title/state/author only, body
-- filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports, doc comments and
-- `main`/`H1`/`H2` types only, with proof lines
-- suppressed; a broad issue search also returned
-- unrelated issue titles. No upstream proof,
-- pull request or reduction proof body was
-- read, and no code was copied. This is our
-- own proof, not a claim to a new upstream
-- solution.

namespace OeisA186255H1


/-- One-step form of `u`, for kernel evaluation. -/
def v : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      if n = 0 then 1
      else Int.natAbs ((v n : ℤ) - (Nat.gcd (v n) (3 * n + 2) : ℤ))

theorem u_eq_v : ∀ n : ℕ, OMA.S_oeis_a186255.u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rfl
    · rfl
    · have h := ih (n + 1) (by omega)
      show Int.natAbs ((OMA.S_oeis_a186255.u (n + 1) : ℤ) -
            (Nat.gcd (OMA.S_oeis_a186255.u (n + 1)) (3 * (n + 2) - 1) : ℤ)) =
          (if n + 1 = 0 then 1
           else Int.natAbs ((v (n + 1) : ℤ) -
             (Nat.gcd (v (n + 1)) (3 * (n + 1) + 2) : ℤ)))
      rw [if_neg (by omega), h]
      rw [show 3 * (n + 2) - 1 = 3 * (n + 1) + 2 from by omega]

set_option maxRecDepth 20000 in
theorem zeros_le_3000 :
    ∀ n : ℕ, n ≤ 3000 → v n = 0 →
      n = 2 ∨ n = 5 ∨ n = 23 ∨ n = 89 ∨ n = 337 ∨ n = 1335 := by
  decide +kernel

theorem h1 :
    ∀ n : ℕ, 2 < n → n ≤ 3000 → OMA.S_oeis_a186255.u n = 0 → (3 * n + 2).Prime := by
  intro n hn2 hn3000 hz
  have hv : v n = 0 := by rw [← u_eq_v n]; exact hz
  rcases zeros_le_3000 n hn3000 hv with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end OeisA186255H1

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 :=
  OeisA186255H1.h1
