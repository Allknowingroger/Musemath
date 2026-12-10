import OMAReductions.R_oeis_a058887_R1
import Mathlib.Tactic

-- Step oeis-a058887.R1.H1: hypothesis H1 of
-- reduction oeis-a058887.R1
-- Credit: @Allknowingroger
--
--
-- # Left to Solve step oeis-a058887.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a058887.R1`: `271129` is prime and is a
-- Sierpinski number, i.e. it is odd and
-- `271129 * 2 ^ n + 1` is not prime for any
-- `n ≥ 1`. The minimality tail `H2` (every prime
-- Sierpinski number is at least `271129`) is not
-- proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a058887.R1.H1
-- Source sequence: https://oeis.org/A058887
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `IsSierpinski k` is
-- `Odd k ∧ ∀ n : ℕ, 1 ≤ n → ¬ (k * 2 ^ n + 1).Prime`,
-- `H1` is `Nat.Prime 271129 ∧ IsSierpinski 271129`
-- and `H2` is the minimality tail (statement
-- `sorry` count 1, only statement `main`;
-- reductions `sorry` count 0).
--
-- Proof: primality of `271129` by `norm_num`.
-- For compositeness, our own covering set
-- `{3, 5, 7, 13, 17, 241}`: each prime `p` in it
-- satisfies `2 ^ 24 ≡ 1 [MOD p]`, and for every
-- residue `r` of `n` modulo `24` one of them
-- divides `271129 * 2 ^ r + 1` (kernel `decide`
-- per residue), hence divides
-- `271129 * 2 ^ n + 1`, which is strictly larger.
--
-- Duplicate status:
-- `proofs/oeis-a058887.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 923 chars,
-- `sorry` count 0), and pull request #20286 by
-- @ahmeterdempmk is closed and merged
-- (title/state/author only, body filtered out).
-- Disclosure: the statement/reduction checks
-- printed definition lines, namespaces, imports
-- and `main`/`H1`/`H2` types only, with proof
-- lines suppressed, except that the reduction's
-- trivial glue line for `main` was also printed;
-- seen and not used. No upstream proof, pull
-- request or reduction proof body was read, and
-- no code was copied. This is our own proof,
-- not a claim to a new upstream solution.

namespace OeisA058887H1

open OMA.S_oeis_a058887

/-- If `p ∣ 271129 * 2 ^ (n % 24) + 1` and `2 ^ 24 ≡ 1 [MOD p]`,
then `p ∣ 271129 * 2 ^ n + 1`. -/
theorem dvd_of_mod {p n : ℕ} (hp : 2 ^ 24 % p = 1 % p)
    (h : p ∣ 271129 * 2 ^ (n % 24) + 1) :
    p ∣ 271129 * 2 ^ n + 1 := by
  have h24 : (2 : ℕ) ^ 24 ≡ 1 [MOD p] := hp
  have hn : n = 24 * (n / 24) + n % 24 := (Nat.div_add_mod n 24).symm
  have hpow : (2 : ℕ) ^ n ≡ 2 ^ (n % 24) [MOD p] := by
    conv_lhs => rw [hn, pow_add, pow_mul]
    calc ((2 : ℕ) ^ 24) ^ (n / 24) * 2 ^ (n % 24)
        ≡ 1 ^ (n / 24) * 2 ^ (n % 24) [MOD p] :=
          Nat.ModEq.mul (Nat.ModEq.pow _ h24) (Nat.ModEq.refl _)
      _ = 2 ^ (n % 24) := by simp
  have hmod : 271129 * 2 ^ n + 1 ≡ 271129 * 2 ^ (n % 24) + 1 [MOD p] :=
    Nat.ModEq.add (Nat.ModEq.mul (Nat.ModEq.refl _) hpow) (Nat.ModEq.refl _)
  exact Nat.modEq_zero_iff_dvd.mp
    (hmod.trans (Nat.modEq_zero_iff_dvd.mpr h))

/-- A prime divisor strictly below `271129 * 2 ^ n + 1`
shows the latter is not prime. -/
theorem not_prime_of_dvd {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 271129 * 2 ^ n + 1)
    (hlt : p < 271129 * 2 ^ n + 1) :
    ¬ (271129 * 2 ^ n + 1).Prime := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · exact absurd h (by exact_mod_cast hp.ne_one)
  · omega

theorem h1 : Nat.Prime 271129 ∧ IsSierpinski 271129 := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro n _hn
  have hlt : ∀ p : ℕ, p ≤ 241 → p < 271129 * 2 ^ n + 1 := by
    intro p hp
    have h2 : 271129 ≤ 271129 * 2 ^ n :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hr : n % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 24 <;>
    first
      | exact not_prime_of_dvd (p := 3) (by norm_num)
          (dvd_of_mod (by decide) (by rw [h]; decide)) (hlt 3 (by norm_num))
      | exact not_prime_of_dvd (p := 5) (by norm_num)
          (dvd_of_mod (by decide) (by rw [h]; decide)) (hlt 5 (by norm_num))
      | exact not_prime_of_dvd (p := 7) (by norm_num)
          (dvd_of_mod (by decide) (by rw [h]; decide)) (hlt 7 (by norm_num))
      | exact not_prime_of_dvd (p := 13) (by norm_num)
          (dvd_of_mod (by decide) (by rw [h]; decide)) (hlt 13 (by norm_num))
      | exact not_prime_of_dvd (p := 17) (by norm_num)
          (dvd_of_mod (by decide) (by rw [h]; decide)) (hlt 17 (by norm_num))
      | exact not_prime_of_dvd (p := 241) (by norm_num)
          (dvd_of_mod (by decide) (by rw [h]; decide)) (hlt 241 (by norm_num))

end OeisA058887H1

theorem OMA.solution : OMA.R_oeis_a058887_R1.H1 :=
  OeisA058887H1.h1
