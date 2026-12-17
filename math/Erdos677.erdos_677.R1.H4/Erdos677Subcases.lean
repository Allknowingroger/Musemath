import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Erdős 677, step H4 — subcases (explicitly non-progress)

Step H4 asks: for `5 ≤ k` and `m ≥ n + k`,
`Finset.lcmInterval m k ≠ Finset.lcmInterval n k`, where
`Finset.lcmInterval` is defined upstream (not in Mathlib).

This file does **not** prove H4.  It studies an own-definition
interval lcm `L n k = lcm {n, n+1, …, n+k-1}` (the convention is
disclosed here and may differ by a shift from the upstream one) and
proves, sorry-free:

* every element of the interval divides `L n k`;
* `L n k ∣ L n (k+1)` (monotonicity in the length);
* `L n k ∣ Nat.factorial (n + k - 1)`;
* a distinctness criterion: if the later interval `[m, m+k-1]`
  contains a prime `p > n + k - 1`, then `L m k ≠ L n k`;
* the H4-shaped corollary under that extra prime hypothesis
  (no condition `5 ≤ k` is needed for this criterion);
* exact small values `L 1 5 = 60`, `L 6 5 = 2520`,
  `L 11 5 = 60060`, pairwise distinct.

The general H4 statement — where the later interval need not
contain such a prime — is untouched.  Independently written;
no upstream code read or copied.  No `sorry`/`admit`/`native_decide`.
-/

namespace Erdos677Subcases

/-- Own-definition interval lcm: lcm of `{n, …, n + k - 1}`. -/
def L (n k : ℕ) : ℕ := (Finset.Icc n (n + k - 1)).lcm id

/-- Every element of the interval divides the interval lcm. -/
theorem dvd_L {n k x : ℕ} (hx : x ∈ Finset.Icc n (n + k - 1)) :
    x ∣ L n k :=
  Finset.dvd_lcm hx

/-- Monotonicity in the interval length. -/
theorem L_dvd_succ (n k : ℕ) : L n k ∣ L n (k + 1) := by
  apply Finset.lcm_mono
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  omega

/-- The interval lcm divides the factorial of the right endpoint
(when the interval is nonempty, i.e. `1 ≤ k`, and `n ≥ 1` so every
element is positive). -/
theorem L_dvd_factorial {n k : ℕ} (hn : 1 ≤ n) :
    L n k ∣ Nat.factorial (n + k - 1) := by
  apply Finset.lcm_dvd
  intro x hx
  simp only [Finset.mem_Icc] at hx
  exact Nat.dvd_factorial (lt_of_lt_of_le hn hx.1) hx.2

/-- Distinctness criterion: if the later interval `[m, m+k-1]`
contains a prime `p` strictly above the earlier interval's right
endpoint `n + k - 1`, then `L m k ≠ L n k`. -/
theorem L_ne_of_prime {m n k p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hpm : p ∈ Finset.Icc m (m + k - 1)) (hpn : n + k - 1 < p) :
    L m k ≠ L n k := by
  intro h
  have h1 : p ∣ L n k := h ▸ Finset.dvd_lcm hpm
  have h2 : p ∣ Nat.factorial (n + k - 1) := dvd_trans h1 (L_dvd_factorial hn)
  have h3 : p ≤ n + k - 1 := (hp.dvd_factorial).mp h2
  omega

/-- H4-shaped corollary under the extra hypothesis that the later
interval contains a prime above the earlier interval.  The
hypotheses `5 ≤ k` and `m ≥ n + k` of H4 are not needed here; the
extra prime hypothesis is exactly what H4 does not give. -/
theorem h4_shape_of_prime {m n k p : ℕ} (hn : 1 ≤ n) (_hk : 5 ≤ k)
    (_hm : m ≥ n + k) (hp : p.Prime)
    (hpm : p ∈ Finset.Icc m (m + k - 1)) (hpn : n + k - 1 < p) :
    L m k ≠ L n k :=
  L_ne_of_prime hn hp hpm hpn

/-- Exact small values, kernel `decide` (no `native_decide`). -/
theorem L_one_five : L 1 5 = 60 := by decide

theorem L_six_five : L 6 5 = 2520 := by decide

theorem L_eleven_five : L 11 5 = 60060 := by decide

/-- The three length-5 values above are pairwise distinct, as H4
would predict for these instances. -/
theorem small_distinct : L 6 5 ≠ L 1 5 ∧ L 11 5 ≠ L 6 5 ∧
    L 11 5 ≠ L 1 5 := by
  rw [L_one_five, L_six_five, L_eleven_five]
  norm_num

end Erdos677Subcases

#print axioms Erdos677Subcases.dvd_L
#print axioms Erdos677Subcases.L_dvd_succ
#print axioms Erdos677Subcases.L_dvd_factorial
#print axioms Erdos677Subcases.L_ne_of_prime
#print axioms Erdos677Subcases.h4_shape_of_prime
#print axioms Erdos677Subcases.L_one_five
#print axioms Erdos677Subcases.L_six_five
#print axioms Erdos677Subcases.L_eleven_five
#print axioms Erdos677Subcases.small_distinct
