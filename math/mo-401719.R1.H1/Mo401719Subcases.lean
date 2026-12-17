/-
Subcases of mo-401719.R1.H1 (explicitly non-progress):
the target is `∀ a : ℤ, a ≠ 0 → Irrational (Real.exp (a : ℝ))`.
Proved here: the cases a = 1 and a = -1, via the exp series
tail bound (N! * e lies strictly between consecutive integers
for N ≥ 2), plus positivity and the reciprocal relation.
The general nonzero integer case is untouched.
Independently written; no sorry/admit/native_decide.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace Mo401719Subcases

theorem exp_one_eq_tsum : Real.exp 1 = ∑' n : ℕ, (1:ℝ) / n.factorial := by
  rw [Real.exp_eq_exp_ℝ]
  simp [NormedSpace.exp_eq_tsum_div]

theorem summable_inv_factorial : Summable (fun n : ℕ => (1:ℝ) / n.factorial) := by
  simpa using Real.summable_pow_div_factorial 1

theorem factorial_ge (N k : ℕ) :
    (N + 1).factorial * (N + 1) ^ k ≤ (N + 1 + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : N + 1 + (k + 1) = (N + 1 + k) + 1 := by ring
    rw [h1, Nat.factorial_succ, pow_succ]
    calc (N + 1).factorial * ((N + 1) ^ k * (N + 1))
        = ((N + 1).factorial * (N + 1) ^ k) * (N + 1) := by ring
      _ ≤ (N + 1 + k).factorial * (N + 1 + k + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = (N + 1 + k + 1).factorial := by
          rw [Nat.factorial_succ]; ring


theorem tail_summable (N : ℕ) :
    Summable (fun k : ℕ => (1:ℝ) / (N + 1 + k).factorial) := by
  have h := (summable_nat_add_iff (N + 1)).mpr summable_inv_factorial
  exact h.congr (fun k => by rw [add_comm k (N + 1)])

theorem tail_pos (N : ℕ) : 0 < ∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial := by
  exact Summable.tsum_pos (tail_summable N) (fun k => by positivity) 0 (by positivity)

theorem tail_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial) ≤ 1 / (N * N.factorial) := by
  have hterm : ∀ k : ℕ, (1:ℝ) / (N + 1 + k).factorial
      ≤ (1 / (N + 1).factorial) * (1 / (N + 1 : ℝ)) ^ k := by
    intro k
    have h := factorial_ge N k
    have hpos : (0:ℝ) < ((N + 1).factorial * (N + 1) ^ k : ℕ) := by positivity
    have hle : (1:ℝ) / (N + 1 + k).factorial
        ≤ 1 / ((N + 1).factorial * (N + 1) ^ k : ℕ) :=
      one_div_le_one_div_of_le hpos (by exact_mod_cast h)
    refine hle.trans_eq ?_
    push_cast
    field_simp
    rw [← mul_pow, one_div, mul_inv_cancel₀ (by positivity : ((N:ℝ) + 1) ≠ 0)]
    simp
  have hr : (0:ℝ) ≤ 1 / (N + 1 : ℝ) := by positivity
  have hr1 : (1:ℝ) / (N + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < N + 1)]
    have : (1:ℝ) < N + 1 := by exact_mod_cast (by omega : 1 < N + 1)
    linarith
  have hsum : Summable (fun k : ℕ => (1 / (N + 1).factorial : ℝ) * (1 / (N + 1 : ℝ)) ^ k) :=
    Summable.mul_left _ (summable_geometric_of_lt_one hr hr1)
  calc (∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial)
      ≤ ∑' k : ℕ, (1 / (N + 1).factorial : ℝ) * (1 / (N + 1 : ℝ)) ^ k :=
        Summable.tsum_le_tsum hterm (tail_summable N) hsum
    _ = (1 / (N + 1).factorial : ℝ) * (1 - 1 / (N + 1 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]
    _ = 1 / (N * N.factorial) := by
        have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        have hf : (N.factorial : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        rw [show (N:ℝ) + 1 - 1 = N by ring]
        exact div_self hN'


theorem exp_one_irrational : Irrational (Real.exp 1) := by
  rintro ⟨r, hr⟩
  set N := max r.den 2 with hNdef
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNden : r.den ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  -- split series at N+1
  have hsplit := Summable.sum_add_tsum_nat_add (N + 1) summable_inv_factorial
  have htail_eq : (∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial)
      = ∑' k : ℕ, (1:ℝ) / (k + (N + 1)).factorial :=
    tsum_congr (fun k => by rw [add_comm (N + 1) k])
  have he : Real.exp 1
      = (∑ n ∈ Finset.range (N + 1), (1:ℝ) / n.factorial)
        + ∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial := by
    rw [exp_one_eq_tsum, ← hsplit, htail_eq]
  -- N! times partial sum is a natural number
  set A : ℕ := ∑ n ∈ Finset.range (N + 1), N.factorial / n.factorial with hAdef
  have hA : (N.factorial : ℝ) * (∑ n ∈ Finset.range (N + 1), (1:ℝ) / n.factorial)
      = A := by
    rw [Finset.mul_sum]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    have hdvd : n.factorial ∣ N.factorial :=
      Nat.factorial_dvd_factorial (by omega)
    rw [mul_one_div, Nat.cast_div hdvd (by exact_mod_cast Nat.factorial_ne_zero n)]
  -- N! times e is an integer
  obtain ⟨c, hc⟩ : r.den ∣ N.factorial :=
    Nat.dvd_factorial r.den_pos hNden
  have hB : (N.factorial : ℝ) * Real.exp 1 = ((c : ℤ) * r.num : ℤ) := by
    rw [← hr, Rat.cast_def, hc]
    push_cast
    field_simp
  -- difference is an integer in (0,1)
  set D : ℝ := (N.factorial : ℝ) * ∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial with hDdef
  have hDint : D = (((c : ℤ) * r.num - A : ℤ) : ℝ) := by
    have : D = (N.factorial : ℝ) * Real.exp 1
        - (N.factorial : ℝ) * (∑ n ∈ Finset.range (N + 1), (1:ℝ) / n.factorial) := by
      rw [hDdef, he]; ring
    rw [this, hB, hA]
    push_cast
    ring
  have hDpos : 0 < D := by
    rw [hDdef]
    exact mul_pos (by positivity) (tail_pos N)
  have hDlt : D < 1 := by
    have hle : D ≤ 1 / N := by
      rw [hDdef]
      calc (N.factorial : ℝ) * ∑' k : ℕ, (1:ℝ) / (N + 1 + k).factorial
          ≤ (N.factorial : ℝ) * (1 / (N * N.factorial)) :=
            mul_le_mul_of_nonneg_left (tail_le N hN1) (by positivity)
        _ = 1 / N := by
            field_simp
    have h1N : (1:ℝ) / N < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < N))]
      exact_mod_cast (by omega : 1 < N)
    linarith
  have hz1 : (0:ℤ) < (c : ℤ) * r.num - A := by
    have : (0:ℝ) < (((c : ℤ) * r.num - A : ℤ) : ℝ) := hDint ▸ hDpos
    exact_mod_cast this
  have hz2 : (c : ℤ) * r.num - A < 1 := by
    have : (((c : ℤ) * r.num - A : ℤ) : ℝ) < 1 := hDint ▸ hDlt
    exact_mod_cast this
  omega

theorem exp_neg_one_irrational : Irrational (Real.exp (-1)) := by
  have h : Real.exp (-1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
  rw [h]
  exact exp_one_irrational.inv

theorem exp_int_one_irrational : Irrational (Real.exp ((1 : ℤ) : ℝ)) := by
  simpa using exp_one_irrational

theorem exp_int_neg_one_irrational : Irrational (Real.exp ((-1 : ℤ) : ℝ)) := by
  simpa using exp_neg_one_irrational

theorem exp_int_pos (a : ℤ) : 0 < Real.exp (a : ℝ) := Real.exp_pos _

theorem exp_int_neg_eq_inv (a : ℤ) :
    Real.exp ((-a : ℤ) : ℝ) = (Real.exp (a : ℝ))⁻¹ := by
  push_cast
  rw [Real.exp_neg]

end Mo401719Subcases
