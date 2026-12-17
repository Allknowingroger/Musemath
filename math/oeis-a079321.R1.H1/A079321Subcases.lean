import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A079321 subcases (explicitly non-progress)

Target H1 (open here): for `25 ≤ n ≤ 1000`,
`¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime`.

Proved below, independently written:
* a divisor criterion via a modular product recursion (`composite_of`);
* every prime divisor of `F n + 1` exceeds `n` (`prime_dvd_gt`);
* compositeness for the 29 values of `n` in `table` (all in `25..100`),
  each with an explicit small factor, kernel-checked by `decide` on the
  modular recursion (no `native_decide`).

The full range `25..1000` is untouched; this is explicitly non-progress.
-/

namespace A079321Subcases

/-- `F n = ∏ k ∈ Icc 1 n, k ^ k`. -/
def F (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ k

/-- Modular power by linear recursion: `pm a e p = a ^ e % p`. -/
def pm : ℕ → ℕ → ℕ → ℕ
  | _, 0, p => 1 % p
  | a, e + 1, p => (pm a e p * (a % p)) % p

lemma pm_mod (a e p : ℕ) : pm a e p = a ^ e % p := by
  induction e with
  | zero => rfl
  | succ e ih =>
      show (pm a e p * (a % p)) % p = a ^ (e + 1) % p
      rw [ih, pow_succ, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Modular product recursion: `R n p = F n % p`. -/
def R : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | n + 1, p => (R n p * pm (n + 1) (n + 1) p) % p

lemma F_succ (n : ℕ) : F (n + 1) = F n * (n + 1) ^ (n + 1) := by
  unfold F
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

lemma R_eq (n p : ℕ) : R n p = F n % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (R n p * pm (n + 1) (n + 1) p) % p = F (n + 1) % p
      rw [ih, pm_mod, F_succ, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Divisor criterion: if `F n ≡ -1 [MOD p]` (checked via `R`) and
`1 < p ≤ n ^ n`, then `F n + 1` is not prime. -/
theorem composite_of (n p : ℕ) (hp : 1 < p) (hle : p ≤ n ^ n)
    (hmod : R n p = p - 1) : ¬ (F n + 1).Prime := by
  intro hprime
  have hFp : F n % p = p - 1 := by rw [← R_eq]; exact hmod
  have hdvd : p ∣ F n + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hFp,
      Nat.mod_eq_of_lt (show 1 < p by omega)]
    have : p - 1 + 1 = p := by omega
    rw [this, Nat.mod_self]
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · omega
  · have hn : 1 ≤ n := by
      by_contra hc
      interval_cases n
      simp at hle
      omega
    have hleF : n ^ n ≤ F n := by
      unfold F
      apply Finset.single_le_prod' (f := fun k => k ^ k)
      · intro i hi
        exact Nat.one_le_pow i i (Finset.mem_Icc.mp hi).1
      · simp [hn]
    omega

/-- Every prime divisor of `F n + 1` exceeds `n`. -/
theorem prime_dvd_gt {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ F n + 1) :
    n < p := by
  by_contra hc
  push Not at hc
  have hp2 : 2 ≤ p := hp.two_le
  have hmem : p ∈ Finset.Icc 1 n := by simp; omega
  have hdvdF : p ∣ F n := by
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun k => k ^ k) hmem)
    exact dvd_pow_self p (by omega : p ≠ 0)
  have h1 : p ∣ 1 := by
    have := Nat.dvd_sub hdvd hdvdF
    simpa using this
  exact hp.not_dvd_one h1

/-- Explicit small factors: `(n, p)` with `p ∣ F n + 1`, `25 ≤ n ≤ 100`. -/
def table : List (ℕ × ℕ) :=
  [(26, 983),
    (27, 53),
    (29, 31),
    (30, 31),
    (32, 337),
    (34, 167),
    (39, 47),
    (40, 499),
    (41, 43),
    (42, 43),
    (45, 53),
    (46, 71),
    (48, 223),
    (49, 89),
    (52, 503),
    (58, 73),
    (59, 349),
    (65, 67),
    (66, 67),
    (69, 71),
    (70, 71),
    (73, 83),
    (74, 563),
    (79, 953),
    (84, 127),
    (90, 181),
    (93, 443),
    (94, 181),
    (95, 167)]

set_option maxRecDepth 10000 in
theorem table_composite : ∀ np ∈ table, ¬ (F np.1 + 1).Prime := by
  intro np h
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of 26 983 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 27 53 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 29 31 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 30 31 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 32 337 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 34 167 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 39 47 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 40 499 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 41 43 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 42 43 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 45 53 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 46 71 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 48 223 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 49 89 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 52 503 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 58 73 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 59 349 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 65 67 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 66 67 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 69 71 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 70 71 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 73 83 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 74 563 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 79 953 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 84 127 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 90 181 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 93 443 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 94 181 (by norm_num) (by norm_num) (by decide)
  · exact composite_of 95 167 (by norm_num) (by norm_num) (by decide)

/-- The table cases in the exact form of H1. -/
theorem table_H1 (n : ℕ) (h : ∃ p, (n, p) ∈ table) :
    ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime := by
  obtain ⟨p, hp⟩ := h
  have := table_composite (n, p) hp
  simpa [F] using this

#print axioms composite_of
#print axioms prime_dvd_gt
#print axioms table_composite
#print axioms table_H1

end A079321Subcases
