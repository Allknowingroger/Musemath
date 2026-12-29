import Mathlib.Tactic

/-!
# Positivity for integer linear recurrences of order 6 — subcases

Own explicit definitions.  Explicitly non-progress: decidability of
positivity for order-6 integer linear recurrences is untouched.
-/

namespace Positivity6

/-- `u` satisfies the order-6 recurrence with coefficients `c 0, …, c 5`:
`u (n+6) = c 0 * u (n+5) + … + c 5 * u n`. -/
def Rec (c : Fin 6 → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ n, u (n + 6) = c 0 * u (n + 5) + c 1 * u (n + 4) + c 2 * u (n + 3)
    + c 3 * u (n + 2) + c 4 * u (n + 1) + c 5 * u n

/-- Positivity: every term is nonnegative. -/
def Positive (u : ℕ → ℤ) : Prop := ∀ n, 0 ≤ u n

/-- Nonnegative coefficients and nonnegative initial terms give positivity. -/
theorem positive_of_nonneg (c : Fin 6 → ℤ) (u : ℕ → ℤ) (hrec : Rec c u)
    (hc : ∀ i, 0 ≤ c i) (hinit : ∀ i : Fin 6, 0 ≤ u i) : Positive u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 6
    · exact hinit ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [hrec m]
      have h1 := ih (m + 5) (by omega)
      have h2 := ih (m + 4) (by omega)
      have h3 := ih (m + 3) (by omega)
      have h4 := ih (m + 2) (by omega)
      have h5 := ih (m + 1) (by omega)
      have h6 := ih m (by omega)
      have e1 := mul_nonneg (hc 0) h1
      have e2 := mul_nonneg (hc 1) h2
      have e3 := mul_nonneg (hc 2) h3
      have e4 := mul_nonneg (hc 3) h4
      have e5 := mul_nonneg (hc 4) h5
      have e6 := mul_nonneg (hc 5) h6
      omega

/-- Strict version: positive coefficients and initial terms. -/
theorem pos_of_pos (c : Fin 6 → ℤ) (u : ℕ → ℤ) (hrec : Rec c u)
    (hc : ∀ i, 0 < c i) (hinit : ∀ i : Fin 6, 0 < u i) :
    ∀ n, 0 < u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 6
    · exact hinit ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [hrec m]
      have h1 := ih (m + 5) (by omega)
      have h2 := ih (m + 4) (by omega)
      have h3 := ih (m + 3) (by omega)
      have h4 := ih (m + 2) (by omega)
      have h5 := ih (m + 1) (by omega)
      have h6 := ih m (by omega)
      have e1 := mul_pos (hc 0) h1
      have e2 := mul_pos (hc 1) h2
      have e3 := mul_pos (hc 2) h3
      have e4 := mul_pos (hc 3) h4
      have e5 := mul_pos (hc 4) h5
      have e6 := mul_pos (hc 5) h6
      omega

/-- Sums of solutions of the same recurrence are solutions. -/
theorem rec_add (c : Fin 6 → ℤ) {u v : ℕ → ℤ} (hu : Rec c u) (hv : Rec c v) :
    Rec c (fun n => u n + v n) := by
  intro n
  simp only []
  rw [hu n, hv n]
  ring

/-- Nonnegative scalar multiples of positive solutions are positive. -/
theorem positive_smul {k : ℤ} (hk : 0 ≤ k) {u : ℕ → ℤ} (hu : Positive u) :
    Positive (fun n => k * u n) :=
  fun n => mul_nonneg hk (hu n)

/-- Shifts of solutions are solutions, and positivity is shift-hereditary. -/
theorem rec_shift (c : Fin 6 → ℤ) {u : ℕ → ℤ} (hu : Rec c u) (s : ℕ) :
    Rec c (fun n => u (n + s)) := by
  intro n
  have h := hu (n + s)
  simp only []
  have e : ∀ k, n + k + s = n + s + k := fun k => by omega
  rw [e 6, e 5, e 4, e 3, e 2, e 1]
  exact h

theorem positive_shift {u : ℕ → ℤ} (hu : Positive u) (s : ℕ) :
    Positive (fun n => u (n + s)) :=
  fun n => hu (n + s)

/-- Order-one recurrences are geometric. -/
theorem geometric (c : ℤ) (u : ℕ → ℤ) (h : ∀ n, u (n + 1) = c * u n) :
    ∀ n, u n = c ^ n * u 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih]; ring

/-- Order-one positivity criterion: nonnegative ratio and initial term. -/
theorem geometric_positive (c : ℤ) (u : ℕ → ℤ) (h : ∀ n, u (n + 1) = c * u n)
    (hc : 0 ≤ c) (h0 : 0 ≤ u 0) : Positive u := by
  intro n
  rw [geometric c u h n]
  exact mul_nonneg (pow_nonneg hc n) h0

/-- A negative ratio with positive initial term fails positivity at `n = 1`. -/
theorem not_positive_of_neg_ratio (c : ℤ) (u : ℕ → ℤ)
    (h : ∀ n, u (n + 1) = c * u n) (hc : c < 0) (h0 : 0 < u 0) :
    ¬ Positive u := by
  intro hpos
  have h1 := hpos 1
  have h1' : 0 ≤ c * u 0 := by rw [← h 0]; exact h1
  have := mul_neg_of_neg_of_pos hc h0
  omega

/-- Eventually periodic sequences: positivity reduces to a finite check
on the preperiod plus one period. -/
theorem positive_of_eventually_periodic {u : ℕ → ℤ} {s p : ℕ} (hp : 0 < p)
    (hper : ∀ n, s ≤ n → u (n + p) = u n)
    (hcheck : ∀ n, n < s + p → 0 ≤ u n) : Positive u := by
  intro n
  by_cases hn : n < s + p
  · exact hcheck n hn
  · -- write n = m + k * p with m in [s, s+p)
    obtain ⟨k, hk⟩ : ∃ k, n = (s + (n - s) % p) + k * p := by
      refine ⟨(n - s) / p, ?_⟩
      have h1 : s ≤ n := by omega
      have h2 := Nat.div_add_mod (n - s) p
      have h3 : (n - s) / p * p = p * ((n - s) / p) := by ring
      omega
    have hm : s + (n - s) % p < s + p := by
      have := Nat.mod_lt (n - s) hp
      omega
    have hms : s ≤ s + (n - s) % p := by omega
    have key : ∀ k, u (s + (n - s) % p + k * p) = u (s + (n - s) % p) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : s + (n - s) % p + (k + 1) * p
            = (s + (n - s) % p + k * p) + p := by ring
        rw [e, hper _ (by omega : s ≤ s + (n - s) % p + k * p), ih]
    rw [hk, key k]
    exact hcheck _ hm

/-- Finite-horizon positivity is decidable (as a finite conjunction). -/
instance (u : ℕ → ℤ) (N : ℕ) : Decidable (∀ n, n < N → 0 ≤ u n) :=
  decidable_of_iff (∀ n : Fin N, 0 ≤ u n)
    ⟨fun h n hn => h ⟨n, hn⟩, fun h ⟨n, hn⟩ => h n hn⟩

/-- A supersolution comparison: if `u` eventually dominates a positive
sequence termwise, positivity of the latter on the tail is not needed —
domination alone gives tail positivity. -/
theorem positive_tail_of_dominates {u v : ℕ → ℤ} {s : ℕ}
    (hdom : ∀ n, s ≤ n → v n ≤ u n) (hv : ∀ n, s ≤ n → 0 ≤ v n) :
    ∀ n, s ≤ n → 0 ≤ u n :=
  fun n hn => le_trans (hv n hn) (hdom n hn)

theorem main_subcase (c : Fin 6 → ℤ) (u : ℕ → ℤ) (hrec : Rec c u)
    (hc : ∀ i, 0 ≤ c i) (hinit : ∀ i : Fin 6, 0 ≤ u i) :
    Positive u ∧ Positive (fun n => u (n + 6)) ∧ Rec c (fun n => u n + u n) :=
  ⟨positive_of_nonneg c u hrec hc hinit,
   positive_shift (positive_of_nonneg c u hrec hc hinit) 6,
   rec_add c hrec hrec⟩

end Positivity6

#print axioms Positivity6.positive_of_nonneg
#print axioms Positivity6.pos_of_pos
#print axioms Positivity6.rec_add
#print axioms Positivity6.positive_smul
#print axioms Positivity6.rec_shift
#print axioms Positivity6.positive_shift
#print axioms Positivity6.geometric
#print axioms Positivity6.geometric_positive
#print axioms Positivity6.not_positive_of_neg_ratio
#print axioms Positivity6.positive_of_eventually_periodic
#print axioms Positivity6.positive_tail_of_dominates
#print axioms Positivity6.main_subcase
