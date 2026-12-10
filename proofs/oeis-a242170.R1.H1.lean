import OMAReductions.R_oeis_a242170_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a242170.R1.H1: hypothesis H1 of
-- reduction oeis-a242170.R1
-- Credit: @Allknowingroger
--
-- -- # Left to Solve step oeis-a242170.R1.H1
-- --
-- -- This file proves hypothesis `H1` of reduction
-- -- `oeis-a242170.R1`: for every `n` with
-- -- `1 < n ≤ 100` there is a prime `p` dividing
-- -- `centralTrinomial n` and dividing no
-- -- `centralTrinomial k` for `0 < k < n`. The
-- -- other hypothesis of the reduction (`H2`, the
-- -- same statement for `100 < n`) is not proved
-- -- here.
-- --
-- -- Problem page:
-- -- https://lefttosolve.com/p/oeis-a242170.R1.H1
-- -- Source sequence: https://oeis.org/A242170
-- -- Exact formal statement verified 2026-12-10
-- -- from upstream statement/reduction definition
-- -- lines only, with reduction proof lines
-- -- filtered out before printing:
-- -- `centralTrinomial n = ∑ k ∈ Finset.range (n / 2 + 1),
-- -- n.choose (2 * k) * (2 * k).choose k` and `H1` is
-- -- `∀ n : ℕ, 1 < n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧
-- -- p ∣ centralTrinomial n ∧ ∀ k : ℕ, 0 < k → k < n →
-- -- ¬ p ∣ centralTrinomial k`
-- -- (statement `sorry` count 1, only statement
-- -- `main`; reductions `sorry` count 0).
-- --
-- -- Proof: an explicit primitive prime witness
-- -- for each `n = 2..100` (the largest is the
-- -- 38-digit prime for `n = 95`), found by direct
-- -- search and factorisation. Divisibility and
-- -- non-divisibility for all earlier indices are
-- -- checked in one boolean kernel `decide`.
-- -- Primality of witnesses below `2000000` is by
-- -- `norm_num`; larger witnesses (and, recursively,
-- -- large prime factors of `p - 1`) are proved by
-- -- Lucas primality certificates: a primitive
-- -- root `a` with `a ^ (p - 1) = 1` modulo `p` and
-- -- `a ^ ((p - 1) / q) ≠ 1` for every prime factor
-- -- `q` of `p - 1`, the modular powers evaluated
-- -- by a binary `powMod` and kernel `decide`.
-- --
-- -- Duplicate status:
-- -- `proofs/oeis-a242170.R1.H1.lean` is present
-- -- on upstream `lefttosolve2/open-math-agents`
-- -- main (existence/metadata only, 20117 chars,
-- -- `sorry` count 0), and upstream PRs #216115
-- -- `oeis-a242170.R1.H1` by @58trgrgy2s-oss and
-- -- #194049 `[batch] oeis-a242170.R1.H1: primitive
-- -- trinomial divisors through index 100` by
-- -- @Lootheo are open (title/state/author only,
-- -- bodies filtered out). Disclosure: the
-- -- statement/reduction checks printed only
-- -- definition lines, namespaces, imports and
-- -- `main`/`H1`/`H2` types, with reduction proof
-- -- lines filtered out before printing; however,
-- -- the proof-file existence check inadvertently
-- -- printed a few lines of that file beyond
-- -- metadata (its import, a comment restating
-- -- `H1`, namespace/`open` lines, a private lemma
-- -- signature and two `have` lines naming a table
-- -- lookup) — seen, not used, and no code was
-- -- copied. No upstream pull request or
-- -- reduction body was read. This is our own
-- -- proof, not a claim to a new upstream
-- -- solution.

namespace OeisA242170H1

open OMA.S_oeis_a242170


/-- Binary modular exponentiation. -/
def powMod (a e p : ℕ) : ℕ :=
  if e = 0 then 1 % p
  else if e % 2 = 0 then powMod ((a * a) % p) (e / 2) p
  else (a * powMod ((a * a) % p) (e / 2) p) % p
termination_by e
decreasing_by
  all_goals
    apply Nat.div_lt_self _ (by norm_num)
    omega

theorem powMod_eq (p : ℕ) : ∀ e a : ℕ, powMod a e p = a ^ e % p := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro a
    unfold powMod
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he]
      have hlt : e / 2 < e :=
        Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num)
      by_cases hpar : e % 2 = 0
      · rw [if_pos hpar, ih _ hlt]
        have h2e : e = 2 * (e / 2) := by omega
        conv_rhs => rw [h2e]
        rw [pow_mul, Nat.pow_mod]
        simp [Nat.pow_mod, Nat.mul_mod, pow_two]
      · rw [if_neg hpar, ih _ hlt]
        have h2e : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [h2e]
        rw [pow_succ, pow_mul, Nat.pow_mod, Nat.mul_mod]
        simp [Nat.pow_mod, Nat.mul_mod, mul_comm, pow_two]

/-- Lucas primality certificate, with modular
powers checked through `powMod`. -/
theorem prime_of_lucas (p a : ℕ) (hp : 1 < p)
    (ha : powMod a (p - 1) p = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 →
      powMod a ((p - 1) / q) p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [powMod_eq] at ha
    have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp]; exact ha
    push_cast at h
    exact h
  · intro q hq hqd hcon
    apply hd q hq hqd
    rw [powMod_eq]
    have h : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hcon
    rw [ZMod.natCast_eq_natCast_iff] at h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp] at h


theorem prime_2165393 : Nat.Prime 2165393 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 17 := by norm_num
  have hq2 : Nat.Prime 19 := by norm_num
  have hq3 : Nat.Prime 419 := by norm_num
  apply prime_of_lucas 2165393 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 2165393 - 1 = 2 ^ 4 * (17 ^ 1 * (19 ^ 1 * (419 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 17 ∨ q = 19 ∨ q = 419 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_2199803 : Nat.Prime 2199803 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 11 := by norm_num
  have hq2 : Nat.Prime 99991 := by norm_num
  apply prime_of_lucas 2199803 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 2199803 - 1 = 2 ^ 1 * (11 ^ 1 * (99991 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 11 ∨ q = 99991 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_2741119 : Nat.Prime 2741119 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 409 := by norm_num
  have hq3 : Nat.Prime 1117 := by norm_num
  apply prime_of_lucas 2741119 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 2741119 - 1 = 2 ^ 1 * (3 ^ 1 * (409 ^ 1 * (1117 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 409 ∨ q = 1117 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_4055461 : Nat.Prime 4055461 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 5 := by norm_num
  have hq3 : Nat.Prime 257 := by norm_num
  have hq4 : Nat.Prime 263 := by norm_num
  apply prime_of_lucas 4055461 6 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 4055461 - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (257 ^ 1 * (263 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 257 ∨ q = 263 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_4249807 : Nat.Prime 4249807 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 11 := by norm_num
  have hq3 : Nat.Prime 19 := by norm_num
  have hq4 : Nat.Prime 3389 := by norm_num
  apply prime_of_lucas 4249807 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 4249807 - 1 = 2 ^ 1 * (3 ^ 1 * (11 ^ 1 * (19 ^ 1 * (3389 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 19 ∨ q = 3389 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_4542977 : Nat.Prime 4542977 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 19 := by norm_num
  have hq2 : Nat.Prime 467 := by norm_num
  apply prime_of_lucas 4542977 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 4542977 - 1 = 2 ^ 9 * (19 ^ 1 * (467 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 19 ∨ q = 467 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_4645169 : Nat.Prime 4645169 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 11 := by norm_num
  have hq2 : Nat.Prime 26393 := by norm_num
  apply prime_of_lucas 4645169 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 4645169 - 1 = 2 ^ 4 * (11 ^ 1 * (26393 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 11 ∨ q = 26393 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_7804681 : Nat.Prime 7804681 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 5 := by norm_num
  have hq3 : Nat.Prime 13 := by norm_num
  have hq4 : Nat.Prime 5003 := by norm_num
  apply prime_of_lucas 7804681 21 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 7804681 - 1 = 2 ^ 3 * (3 ^ 1 * (5 ^ 1 * (13 ^ 1 * (5003 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 5003 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_7932517 : Nat.Prime 7932517 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 23 := by norm_num
  have hq3 : Nat.Prime 41 := by norm_num
  have hq4 : Nat.Prime 701 := by norm_num
  apply prime_of_lucas 7932517 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 7932517 - 1 = 2 ^ 2 * (3 ^ 1 * (23 ^ 1 * (41 ^ 1 * (701 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 41 ∨ q = 701 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_11378501 : Nat.Prime 11378501 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 7 := by norm_num
  have hq3 : Nat.Prime 3251 := by norm_num
  apply prime_of_lucas 11378501 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 11378501 - 1 = 2 ^ 2 * (5 ^ 3 * (7 ^ 1 * (3251 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 3251 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_13640351 : Nat.Prime 13640351 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 272807 := by norm_num
  apply prime_of_lucas 13640351 7 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 13640351 - 1 = 2 ^ 1 * (5 ^ 2 * (272807 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 272807 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_14432557 : Nat.Prime 14432557 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 811 := by norm_num
  have hq3 : Nat.Prime 1483 := by norm_num
  apply prime_of_lucas 14432557 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 14432557 - 1 = 2 ^ 2 * (3 ^ 1 * (811 ^ 1 * (1483 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 811 ∨ q = 1483 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_17626949 : Nat.Prime 17626949 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 37 := by norm_num
  have hq2 : Nat.Prime 119101 := by norm_num
  apply prime_of_lucas 17626949 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 17626949 - 1 = 2 ^ 2 * (37 ^ 1 * (119101 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 37 ∨ q = 119101 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_17666801 : Nat.Prime 17666801 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 29 := by norm_num
  have hq3 : Nat.Prime 1523 := by norm_num
  apply prime_of_lucas 17666801 6 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 17666801 - 1 = 2 ^ 4 * (5 ^ 2 * (29 ^ 1 * (1523 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 29 ∨ q = 1523 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_20696411 : Nat.Prime 20696411 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 7 := by norm_num
  have hq3 : Nat.Prime 295663 := by norm_num
  apply prime_of_lucas 20696411 6 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 20696411 - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (295663 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 295663 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_41931041 : Nat.Prime 41931041 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 262069 := by norm_num
  apply prime_of_lucas 41931041 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 41931041 - 1 = 2 ^ 5 * (5 ^ 1 * (262069 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 262069 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_42998951 : Nat.Prime 42998951 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 17 := by norm_num
  have hq3 : Nat.Prime 50587 := by norm_num
  apply prime_of_lucas 42998951 7 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 42998951 - 1 = 2 ^ 1 * (5 ^ 2 * (17 ^ 1 * (50587 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 17 ∨ q = 50587 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_48732577 : Nat.Prime 48732577 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 507631 := by norm_num
  apply prime_of_lucas 48732577 5 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 48732577 - 1 = 2 ^ 5 * (3 ^ 1 * (507631 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 507631 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_52635749 : Nat.Prime 52635749 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 11 := by norm_num
  have hq2 : Nat.Prime 1196267 := by norm_num
  apply prime_of_lucas 52635749 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 52635749 - 1 = 2 ^ 2 * (11 ^ 1 * (1196267 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 11 ∨ q = 1196267 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_118994597 : Nat.Prime 118994597 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 7 := by norm_num
  have hq2 : Nat.Prime 4249807 := prime_4249807
  apply prime_of_lucas 118994597 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 118994597 - 1 = 2 ^ 2 * (7 ^ 1 * (4249807 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 7 ∨ q = 4249807 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_130434581 : Nat.Prime 130434581 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 281 := by norm_num
  have hq3 : Nat.Prime 23209 := by norm_num
  apply prime_of_lucas 130434581 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 130434581 - 1 = 2 ^ 2 * (5 ^ 1 * (281 ^ 1 * (23209 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 281 ∨ q = 23209 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_141334409 : Nat.Prime 141334409 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 17666801 := prime_17666801
  apply prime_of_lucas 141334409 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 141334409 - 1 = 2 ^ 3 * (17666801 ^ 1) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 17666801 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow hd0))
  rcases hor with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem prime_207178897 : Nat.Prime 207178897 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 179 := by norm_num
  have hq3 : Nat.Prime 24113 := by norm_num
  apply prime_of_lucas 207178897 15 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 207178897 - 1 = 2 ^ 4 * (3 ^ 1 * (179 ^ 1 * (24113 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 179 ∨ q = 24113 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_348635249 : Nat.Prime 348635249 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 13 := by norm_num
  have hq2 : Nat.Prime 59 := by norm_num
  have hq3 : Nat.Prime 28409 := by norm_num
  apply prime_of_lucas 348635249 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 348635249 - 1 = 2 ^ 4 * (13 ^ 1 * (59 ^ 1 * (28409 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 13 ∨ q = 59 ∨ q = 28409 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_493496453 : Nat.Prime 493496453 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 6131 := by norm_num
  have hq2 : Nat.Prime 20123 := by norm_num
  apply prime_of_lucas 493496453 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 493496453 - 1 = 2 ^ 2 * (6131 ^ 1 * (20123 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 6131 ∨ q = 20123 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_624744053 : Nat.Prime 624744053 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 71 := by norm_num
  have hq2 : Nat.Prime 2199803 := prime_2199803
  apply prime_of_lucas 624744053 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 624744053 - 1 = 2 ^ 2 * (71 ^ 1 * (2199803 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 71 ∨ q = 2199803 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_667293251 : Nat.Prime 667293251 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 13 := by norm_num
  have hq3 : Nat.Prime 23 := by norm_num
  have hq4 : Nat.Prime 79 := by norm_num
  have hq5 : Nat.Prime 113 := by norm_num
  apply prime_of_lucas 667293251 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 667293251 - 1 = 2 ^ 1 * (5 ^ 3 * (13 ^ 1 * (23 ^ 1 * (79 ^ 1 * (113 ^ 1))))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 13 ∨ q = 23 ∨ q = 79 ∨ q = 113 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            rcases (hq.prime.dvd_mul.mp hd3) with h4 | hd4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow h4))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq5).mp (hq.prime.dvd_of_dvd_pow hd4))))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_675602617 : Nat.Prime 675602617 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 13 := by norm_num
  have hq3 : Nat.Prime 2165393 := prime_2165393
  apply prime_of_lucas 675602617 5 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 675602617 - 1 = 2 ^ 3 * (3 ^ 1 * (13 ^ 1 * (2165393 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 2165393 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_933978809 : Nat.Prime 933978809 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 7 := by norm_num
  have hq2 : Nat.Prime 61 := by norm_num
  have hq3 : Nat.Prime 139 := by norm_num
  have hq4 : Nat.Prime 281 := by norm_num
  apply prime_of_lucas 933978809 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 933978809 - 1 = 2 ^ 3 * (7 ^ 2 * (61 ^ 1 * (139 ^ 1 * (281 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 7 ∨ q = 61 ∨ q = 139 ∨ q = 281 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_1304394227 : Nat.Prime 1304394227 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 37 := by norm_num
  have hq2 : Nat.Prime 17626949 := prime_17626949
  apply prime_of_lucas 1304394227 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 1304394227 - 1 = 2 ^ 1 * (37 ^ 1 * (17626949 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 37 ∨ q = 17626949 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_6581868023 : Nat.Prime 6581868023 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 191 := by norm_num
  have hq2 : Nat.Prime 383 := by norm_num
  have hq3 : Nat.Prime 44987 := by norm_num
  apply prime_of_lucas 6581868023 5 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 6581868023 - 1 = 2 ^ 1 * (191 ^ 1 * (383 ^ 1 * (44987 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 191 ∨ q = 383 ∨ q = 44987 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_7973036327 : Nat.Prime 7973036327 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 983 := by norm_num
  have hq2 : Nat.Prime 4055461 := prime_4055461
  apply prime_of_lucas 7973036327 5 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 7973036327 - 1 = 2 ^ 1 * (983 ^ 1 * (4055461 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 983 ∨ q = 4055461 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_8649063757 : Nat.Prime 8649063757 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 11071 := by norm_num
  have hq3 : Nat.Prime 21701 := by norm_num
  apply prime_of_lucas 8649063757 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 8649063757 - 1 = 2 ^ 2 * (3 ^ 2 * (11071 ^ 1 * (21701 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 11071 ∨ q = 21701 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_31551555041 : Nat.Prime 31551555041 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 19 := by norm_num
  have hq3 : Nat.Prime 907 := by norm_num
  have hq4 : Nat.Prime 11443 := by norm_num
  apply prime_of_lucas 31551555041 7 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 31551555041 - 1 = 2 ^ 5 * (5 ^ 1 * (19 ^ 1 * (907 ^ 1 * (11443 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 19 ∨ q = 907 ∨ q = 11443 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_63883006907 : Nat.Prime 63883006907 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 83 := by norm_num
  have hq2 : Nat.Prime 9689 := by norm_num
  have hq3 : Nat.Prime 39719 := by norm_num
  apply prime_of_lucas 63883006907 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 63883006907 - 1 = 2 ^ 1 * (83 ^ 1 * (9689 ^ 1 * (39719 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 83 ∨ q = 9689 ∨ q = 39719 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_111622508579 : Nat.Prime 111622508579 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 7 := by norm_num
  have hq2 : Nat.Prime 7973036327 := prime_7973036327
  apply prime_of_lucas 111622508579 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 111622508579 - 1 = 2 ^ 1 * (7 ^ 1 * (7973036327 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 7 ∨ q = 7973036327 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_155866867799 : Nat.Prime 155866867799 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 1693 := by norm_num
  have hq2 : Nat.Prime 3823 := by norm_num
  have hq3 : Nat.Prime 12041 := by norm_num
  apply prime_of_lucas 155866867799 11 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 155866867799 - 1 = 2 ^ 1 * (1693 ^ 1 * (3823 ^ 1 * (12041 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 1693 ∨ q = 3823 ∨ q = 12041 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_268449141731 : Nat.Prime 268449141731 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 7 := by norm_num
  have hq3 : Nat.Prime 11 := by norm_num
  have hq4 : Nat.Prime 348635249 := prime_348635249
  apply prime_of_lucas 268449141731 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 268449141731 - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1 * (348635249 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 348635249 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_328668637699 : Nat.Prime 328668637699 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 37 := by norm_num
  have hq3 : Nat.Prime 493496453 := prime_493496453
  apply prime_of_lucas 328668637699 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 328668637699 - 1 = 2 ^ 1 * (3 ^ 2 * (37 ^ 1 * (493496453 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 493496453 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_2062225210273 : Nat.Prime 2062225210273 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 23 := by norm_num
  have hq3 : Nat.Prime 933978809 := prime_933978809
  apply prime_of_lucas 2062225210273 13 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 2062225210273 - 1 = 2 ^ 5 * (3 ^ 1 * (23 ^ 1 * (933978809 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 933978809 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_3648489693619 : Nat.Prime 3648489693619 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 7 := by norm_num
  have hq3 : Nat.Prime 11 := by norm_num
  have hq4 : Nat.Prime 43 := by norm_num
  have hq5 : Nat.Prime 67 := by norm_num
  have hq6 : Nat.Prime 2741119 := prime_2741119
  apply prime_of_lucas 3648489693619 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 3648489693619 - 1 = 2 ^ 1 * (3 ^ 1 * (7 ^ 1 * (11 ^ 1 * (43 ^ 1 * (67 ^ 1 * (2741119 ^ 1)))))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 43 ∨ q = 67 ∨ q = 2741119 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            rcases (hq.prime.dvd_mul.mp hd3) with h4 | hd4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow h4))))))
            ·
              rcases (hq.prime.dvd_mul.mp hd4) with h5 | hd5
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq5).mp (hq.prime.dvd_of_dvd_pow h5)))))))
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq6).mp (hq.prime.dvd_of_dvd_pow hd5)))))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_15335983944431 : Nat.Prime 15335983944431 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 127 := by norm_num
  have hq3 : Nat.Prime 37649 := by norm_num
  have hq4 : Nat.Prime 320741 := by norm_num
  apply prime_of_lucas 15335983944431 19 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 15335983944431 - 1 = 2 ^ 1 * (5 ^ 1 * (127 ^ 1 * (37649 ^ 1 * (320741 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 127 ∨ q = 37649 ∨ q = 320741 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_112068998613317 : Nat.Prime 112068998613317 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 251 := by norm_num
  have hq2 : Nat.Prime 111622508579 := prime_111622508579
  apply prime_of_lucas 112068998613317 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 112068998613317 - 1 = 2 ^ 2 * (251 ^ 1 * (111622508579 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 251 ∨ q = 111622508579 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_1778776160687843 : Nat.Prime 1778776160687843 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 163 := by norm_num
  have hq2 : Nat.Prime 829 := by norm_num
  have hq3 : Nat.Prime 6581868023 := prime_6581868023
  apply prime_of_lucas 1778776160687843 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 1778776160687843 - 1 = 2 ^ 1 * (163 ^ 1 * (829 ^ 1 * (6581868023 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 163 ∨ q = 829 ∨ q = 6581868023 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_1951263379834229 : Nat.Prime 1951263379834229 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 56401 := by norm_num
  have hq2 : Nat.Prime 8649063757 := prime_8649063757
  apply prime_of_lucas 1951263379834229 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 1951263379834229 - 1 = 2 ^ 2 * (56401 ^ 1 * (8649063757 ^ 1)) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 56401 ∨ q = 8649063757 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow hd1)))
  rcases hor with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_3012918405723139 : Nat.Prime 3012918405723139 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 11 := by norm_num
  have hq3 : Nat.Prime 89 := by norm_num
  have hq4 : Nat.Prime 64661 := by norm_num
  have hq5 : Nat.Prime 7932517 := prime_7932517
  apply prime_of_lucas 3012918405723139 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 3012918405723139 - 1 = 2 ^ 1 * (3 ^ 1 * (11 ^ 1 * (89 ^ 1 * (64661 ^ 1 * (7932517 ^ 1))))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 89 ∨ q = 64661 ∨ q = 7932517 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            rcases (hq.prime.dvd_mul.mp hd3) with h4 | hd4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow h4))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq5).mp (hq.prime.dvd_of_dvd_pow hd4))))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_5073466546857451 : Nat.Prime 5073466546857451 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 5 := by norm_num
  have hq3 : Nat.Prime 7 := by norm_num
  have hq4 : Nat.Prime 31 := by norm_num
  have hq5 : Nat.Prime 155866867799 := prime_155866867799
  apply prime_of_lucas 5073466546857451 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 5073466546857451 - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 2 * (7 ^ 1 * (31 ^ 1 * (155866867799 ^ 1))))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 155866867799 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            rcases (hq.prime.dvd_mul.mp hd3) with h4 | hd4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow h4))))))
            ·
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq5).mp (hq.prime.dvd_of_dvd_pow hd4))))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_6403924611094793 : Nat.Prime 6403924611094793 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 739 := by norm_num
  have hq2 : Nat.Prime 9103 := by norm_num
  have hq3 : Nat.Prime 118994597 := prime_118994597
  apply prime_of_lucas 6403924611094793 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 6403924611094793 - 1 = 2 ^ 3 * (739 ^ 1 * (9103 ^ 1 * (118994597 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 739 ∨ q = 9103 ∨ q = 118994597 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_923472380318069459 : Nat.Prime 923472380318069459 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 67 := by norm_num
  have hq2 : Nat.Prime 1559 := by norm_num
  have hq3 : Nat.Prime 31277 := by norm_num
  have hq4 : Nat.Prime 141334409 := prime_141334409
  apply prime_of_lucas 923472380318069459 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 923472380318069459 - 1 = 2 ^ 1 * (67 ^ 1 * (1559 ^ 1 * (31277 ^ 1 * (141334409 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 67 ∨ q = 1559 ∨ q = 31277 ∨ q = 141334409 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_2110898690160384409 : Nat.Prime 2110898690160384409 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 5437 := by norm_num
  have hq3 : Nat.Prime 781631 := by norm_num
  have hq4 : Nat.Prime 20696411 := prime_20696411
  apply prime_of_lucas 2110898690160384409 7 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 2110898690160384409 - 1 = 2 ^ 3 * (3 ^ 1 * (5437 ^ 1 * (781631 ^ 1 * (20696411 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 5437 ∨ q = 781631 ∨ q = 20696411 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_1830367931934795473989 : Nat.Prime 1830367931934795473989 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 4645169 := prime_4645169
  have hq3 : Nat.Prime 3648489693619 := prime_3648489693619
  apply prime_of_lucas 1830367931934795473989 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 1830367931934795473989 - 1 = 2 ^ 2 * (3 ^ 3 * (4645169 ^ 1 * (3648489693619 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 4645169 ∨ q = 3648489693619 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_20373341982146953703549 : Nat.Prime 20373341982146953703549 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 2423 := by norm_num
  have hq2 : Nat.Prime 18757 := by norm_num
  have hq3 : Nat.Prime 112068998613317 := prime_112068998613317
  apply prime_of_lucas 20373341982146953703549 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 20373341982146953703549 - 1 = 2 ^ 2 * (2423 ^ 1 * (18757 ^ 1 * (112068998613317 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 2423 ∨ q = 18757 ∨ q = 112068998613317 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_823368070115768733505273 : Nat.Prime 823368070115768733505273 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 43 := by norm_num
  have hq3 : Nat.Prime 271 := by norm_num
  have hq4 : Nat.Prime 607 := by norm_num
  have hq5 : Nat.Prime 4919 := by norm_num
  have hq6 : Nat.Prime 328668637699 := prime_328668637699
  apply prime_of_lucas 823368070115768733505273 5 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 823368070115768733505273 - 1 = 2 ^ 3 * (3 ^ 2 * (43 ^ 1 * (271 ^ 1 * (607 ^ 1 * (4919 ^ 1 * (328668637699 ^ 1)))))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 43 ∨ q = 271 ∨ q = 607 ∨ q = 4919 ∨ q = 328668637699 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            rcases (hq.prime.dvd_mul.mp hd3) with h4 | hd4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow h4))))))
            ·
              rcases (hq.prime.dvd_mul.mp hd4) with h5 | hd5
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq5).mp (hq.prime.dvd_of_dvd_pow h5)))))))
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq6).mp (hq.prime.dvd_of_dvd_pow hd5)))))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_4685868655893799351816271 : Nat.Prime 4685868655893799351816271 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 23 := by norm_num
  have hq3 : Nat.Prime 20373341982146953703549 := prime_20373341982146953703549
  apply prime_of_lucas 4685868655893799351816271 11 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 4685868655893799351816271 - 1 = 2 ^ 1 * (5 ^ 1 * (23 ^ 1 * (20373341982146953703549 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 23 ∨ q = 20373341982146953703549 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_1817186740124195326154420433013 : Nat.Prime 1817186740124195326154420433013 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 41 := by norm_num
  have hq3 : Nat.Prime 61 := by norm_num
  have hq4 : Nat.Prime 97 := by norm_num
  have hq5 : Nat.Prime 207178897 := prime_207178897
  have hq6 : Nat.Prime 3012918405723139 := prime_3012918405723139
  apply prime_of_lucas 1817186740124195326154420433013 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 1817186740124195326154420433013 - 1 = 2 ^ 2 * (3 ^ 1 * (41 ^ 1 * (61 ^ 1 * (97 ^ 1 * (207178897 ^ 1 * (3012918405723139 ^ 1)))))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 41 ∨ q = 61 ∨ q = 97 ∨ q = 207178897 ∨ q = 3012918405723139 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            rcases (hq.prime.dvd_mul.mp hd3) with h4 | hd4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow h4))))))
            ·
              rcases (hq.prime.dvd_mul.mp hd4) with h5 | hd5
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq5).mp (hq.prime.dvd_of_dvd_pow h5)))))))
              ·
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq6).mp (hq.prime.dvd_of_dvd_pow hd5)))))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_1982115882835268242353521749817 : Nat.Prime 1982115882835268242353521749817 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 11 := by norm_num
  have hq2 : Nat.Prime 43 := by norm_num
  have hq3 : Nat.Prime 268449141731 := prime_268449141731
  have hq4 : Nat.Prime 1951263379834229 := prime_1951263379834229
  apply prime_of_lucas 1982115882835268242353521749817 3 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 1982115882835268242353521749817 - 1 = 2 ^ 3 * (11 ^ 1 * (43 ^ 1 * (268449141731 ^ 1 * (1951263379834229 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 11 ∨ q = 43 ∨ q = 268449141731 ∨ q = 1951263379834229 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_7789119605022351480194233615709309 : Nat.Prime 7789119605022351480194233615709309 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 17 := by norm_num
  have hq2 : Nat.Prime 199 := by norm_num
  have hq3 : Nat.Prime 122839 := by norm_num
  have hq4 : Nat.Prime 4685868655893799351816271 := prime_4685868655893799351816271
  apply prime_of_lucas 7789119605022351480194233615709309 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 7789119605022351480194233615709309 - 1 = 2 ^ 2 * (17 ^ 1 * (199 ^ 1 * (122839 ^ 1 * (4685868655893799351816271 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 17 ∨ q = 199 ∨ q = 122839 ∨ q = 4685868655893799351816271 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_8293640281926827468568774856271333 : Nat.Prime 8293640281926827468568774856271333 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 7 := by norm_num
  have hq2 : Nat.Prime 163 := by norm_num
  have hq3 : Nat.Prime 1817186740124195326154420433013 := prime_1817186740124195326154420433013
  apply prime_of_lucas 8293640281926827468568774856271333 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 8293640281926827468568774856271333 - 1 = 2 ^ 2 * (7 ^ 1 * (163 ^ 1 * (1817186740124195326154420433013 ^ 1))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 7 ∨ q = 163 ∨ q = 1817186740124195326154420433013 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow hd2))))
  rcases hor with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_52015740722339263184737092085706765503 : Nat.Prime 52015740722339263184737092085706765503 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 3 := by norm_num
  have hq2 : Nat.Prime 7 := by norm_num
  have hq3 : Nat.Prime 53 := by norm_num
  have hq4 : Nat.Prime 7789119605022351480194233615709309 := prime_7789119605022351480194233615709309
  apply prime_of_lucas 52015740722339263184737092085706765503 5 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 52015740722339263184737092085706765503 - 1 = 2 ^ 1 * (3 ^ 2 * (7 ^ 1 * (53 ^ 1 * (7789119605022351480194233615709309 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 53 ∨ q = 7789119605022351480194233615709309 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prime_253327996016375185402367538710610995381 : Nat.Prime 253327996016375185402367538710610995381 := by
  have hq0 : Nat.Prime 2 := by norm_num
  have hq1 : Nat.Prime 5 := by norm_num
  have hq2 : Nat.Prime 937 := by norm_num
  have hq3 : Nat.Prime 6403924611094793 := prime_6403924611094793
  have hq4 : Nat.Prime 2110898690160384409 := prime_2110898690160384409
  apply prime_of_lucas 253327996016375185402367538710610995381 2 (by norm_num) (by decide +kernel)
  intro q hq hd
  have hfact : 253327996016375185402367538710610995381 - 1 = 2 ^ 2 * (5 ^ 1 * (937 ^ 1 * (6403924611094793 ^ 1 * (2110898690160384409 ^ 1)))) := by decide +kernel
  rw [hfact] at hd
  have hor : q = 2 ∨ q = 5 ∨ q = 937 ∨ q = 6403924611094793 ∨ q = 2110898690160384409 := by
    rcases (hq.prime.dvd_mul.mp hd) with h0 | hd0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq0).mp (hq.prime.dvd_of_dvd_pow h0))
    ·
      rcases (hq.prime.dvd_mul.mp hd0) with h1 | hd1
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq1).mp (hq.prime.dvd_of_dvd_pow h1)))
      ·
        rcases (hq.prime.dvd_mul.mp hd1) with h2 | hd2
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq2).mp (hq.prime.dvd_of_dvd_pow h2))))
        ·
          rcases (hq.prime.dvd_mul.mp hd2) with h3 | hd3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hq3).mp (hq.prime.dvd_of_dvd_pow h3)))))
          ·
            exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hq4).mp (hq.prime.dvd_of_dvd_pow hd3)))))
  rcases hor with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Primitive prime witnesses, indexed by `n`. -/
def wit : List ℕ :=
  [0, 0, 3, 7, 19, 17, 47, 131, 41, 43, 1279, 503, 113, 2917, 569, 198623, 14083, 26693, 201611, 42998951, 41931041, 52635749, 1296973, 169097, 1451, 1304394227, 107, 233, 173, 2062225210273, 719, 191, 31551555041, 6301, 563, 3769, 967, 9539, 5073466546857451, 4542977, 9739, 923472380318069459, 1778776160687843, 6997, 179, 5167, 11378501, 109, 293, 853, 1830367931934795473989, 193, 7804681, 14432557, 63883006907, 401, 11677, 823368070115768733505273, 48732577, 8431, 2749, 199, 22699, 409, 11311, 709, 52361, 624744053, 72383, 691, 3331, 15427, 300397, 20249, 13640351, 477031, 1982115882835268242353521749817, 675602617, 457, 1024091, 1992623, 667293251, 3119, 130434581, 509, 8293640281926827468568774856271333, 2659, 131861, 52015740722339263184737092085706765503, 269, 277, 383, 5801, 5501, 947, 253327996016375185402367538710610995381, 673, 15335983944431, 283, 2621, 937]

theorem wit_prime : ∀ n : ℕ, 1 < n → n ≤ 100 → (wit[n]!).Prime := by
  intro n hn1 hn2
  interval_cases n
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_42998951
  · exact prime_41931041
  · exact prime_52635749
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_1304394227
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_2062225210273
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_31551555041
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_5073466546857451
  · exact prime_4542977
  · norm_num [wit]
  · exact prime_923472380318069459
  · exact prime_1778776160687843
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_11378501
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_1830367931934795473989
  · norm_num [wit]
  · exact prime_7804681
  · exact prime_14432557
  · exact prime_63883006907
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_823368070115768733505273
  · exact prime_48732577
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_624744053
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_13640351
  · norm_num [wit]
  · exact prime_1982115882835268242353521749817
  · exact prime_675602617
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_667293251
  · norm_num [wit]
  · exact prime_130434581
  · norm_num [wit]
  · exact prime_8293640281926827468568774856271333
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_52015740722339263184737092085706765503
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]
  · exact prime_253327996016375185402367538710610995381
  · norm_num [wit]
  · exact prime_15335983944431
  · norm_num [wit]
  · norm_num [wit]
  · norm_num [wit]

theorem wit_check : (List.range 101).all (fun n => n < 2 ||
    (centralTrinomial n % wit[n]! == 0 &&
      (List.range n).all (fun k => k == 0 || centralTrinomial k % wit[n]! != 0))) = true := by
  decide +kernel

theorem h1 : ∀ n : ℕ, 1 < n → n ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k := by
  intro n hn1 hn2
  refine ⟨wit[n]!, wit_prime n hn1 hn2, ?_, ?_⟩
  · have h := List.all_eq_true.mp wit_check n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · have h0 := (Bool.and_eq_true _ _).mp h |>.1
      simp only [beq_iff_eq] at h0
      exact Nat.dvd_of_mod_eq_zero h0
  · intro k hk0 hkn hdvd
    have h := List.all_eq_true.mp wit_check n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · have h1 := (Bool.and_eq_true _ _).mp h |>.2
      have hk := List.all_eq_true.mp h1 k (List.mem_range.mpr hkn)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hk
      rcases hk with hk | hk
      · omega
      · exact hk (Nat.mod_eq_zero_of_dvd hdvd)

end OeisA242170H1

theorem OMA.solution : OMA.R_oeis_a242170_R1.H1 :=
  OeisA242170H1.h1
