import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# e-dyn-mincut — non-progress subcases (entry 557)

Own explicit definitions.  The posed question — exact fully
dynamic global min cut with polylogarithmic update time,
catalogue known `n ^ o(1)` deterministic exact for small cuts
and pseudo-deterministic polylog update with `Õ(n)` query —
is untouched; no dynamic algorithm and no lower bound is
given here.

Proved shadows: cut values of nonnegative weights are
nonnegative, vanish on the empty and full sets, are unchanged
under complementation for symmetric weights, and a singleton
cut is the weighted degree; cut values add over weight
functions and are monotone and submodular in the set; a
single undirected edge update of size `δ` changes every cut
value by `δ` if it crosses the update and by `0` otherwise,
so the global min-cut value moves by at most `|δ|` under one
edge insertion or deletion (the update-stability shadow); the
min-cut value is at most every weighted degree and is monotone
in the weights.
-/

namespace DynMincutSubcases

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Weight of the directed cut out of `S`. -/
def cut (w : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then w u v else 0

/-- Weighted degree of a vertex. -/
def degree (w : V → V → ℝ) (v : V) : ℝ :=
  ∑ u, w v u

/-- `lam` is the global min-cut value: a lower bound for every
nonempty proper cut, attained by one. -/
def IsMinCutValue (w : V → V → ℝ) (lam : ℝ) : Prop :=
  (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → lam ≤ cut w S) ∧
    ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧ cut w S = lam

/-- Weight function of a single directed edge `a → b`. -/
def edgeWeight (a b : V) (δ : ℝ) : V → V → ℝ :=
  fun u v => if u = a ∧ v = b then δ else 0

theorem cut_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (S : Finset V) : 0 ≤ cut w S := by
  unfold cut
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact hw u v
  · exact le_refl 0

theorem cut_empty (w : V → V → ℝ) : cut w ∅ = 0 := by
  unfold cut
  simp

theorem cut_univ (w : V → V → ℝ) : cut w Finset.univ = 0 := by
  unfold cut
  simp

theorem cut_compl {w : V → V → ℝ} (hsymm : ∀ u v, w u v = w v u)
    (S : Finset V) : cut w Sᶜ = cut w S := by
  unfold cut
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S <;>
    simp [h1, h2, hsymm u v]

theorem cut_singleton {w : V → V → ℝ} (hdiag : ∀ v, w v v = 0)
    (v : V) : cut w {v} = degree w v := by
  unfold cut degree
  rw [Finset.sum_eq_single v]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = v
    · simp [hx, hdiag v]
    · simp [hx]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro x _
    simp [hu]
  · simp

theorem cut_add (w₁ w₂ : V → V → ℝ) (S : Finset V) :
    cut (fun u v => w₁ u v + w₂ u v) S = cut w₁ S + cut w₂ S := by
  unfold cut
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

theorem cut_mono {w₁ w₂ : V → V → ℝ} (h : ∀ u v, w₁ u v ≤ w₂ u v)
    (S : Finset V) : cut w₁ S ≤ cut w₂ S := by
  unfold cut
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  split_ifs
  · exact h u v
  · exact le_refl 0

theorem cut_submodular {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (S T : Finset V) :
    cut w (S ∩ T) + cut w (S ∪ T) ≤ cut w S + cut w T := by
  have hpoint : ∀ u v : V,
      (if u ∈ S ∩ T ∧ v ∉ S ∩ T then w u v else 0) +
        (if u ∈ S ∪ T ∧ v ∉ S ∪ T then w u v else 0) ≤
      (if u ∈ S ∧ v ∉ S then w u v else 0) +
        (if u ∈ T ∧ v ∉ T then w u v else 0) := by
    intro u v
    by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;>
      by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;>
      simp [huS, huT, hvS, hvT, hw u v]
  unfold cut
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  exact hpoint u v

theorem cut_edgeWeight (a b : V) (δ : ℝ) (S : Finset V) :
    cut (edgeWeight a b δ) S =
      if a ∈ S ∧ b ∉ S then δ else 0 := by
  unfold cut edgeWeight
  by_cases h : a ∈ S ∧ b ∉ S
  · rw [if_pos h, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [h]
      · intro x _ hx
        simp [hx]
      · simp
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro x _
      simp [hu]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    by_cases huv : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := huv
      simp [h]
    · simp [huv]

/-- One undirected edge update changes a cut by `δ` exactly
when the cut separates the endpoints. -/
theorem cut_update (w : V → V → ℝ) (a b : V) (δ : ℝ)
    (S : Finset V) :
    cut (fun u v => w u v + edgeWeight a b δ u v +
      edgeWeight b a δ u v) S =
    cut w S + (if (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)
      then δ else 0) := by
  have h1 : cut (fun u v => w u v + edgeWeight a b δ u v +
        edgeWeight b a δ u v) S =
      cut w S + cut (edgeWeight a b δ) S +
        cut (edgeWeight b a δ) S := by
    have := cut_add (fun u v => w u v + edgeWeight a b δ u v)
      (edgeWeight b a δ) S
    rw [cut_add w (edgeWeight a b δ) S] at this
    exact this
  rw [h1, cut_edgeWeight, cut_edgeWeight]
  by_cases hab : a ∈ S ∧ b ∉ S <;> by_cases hba : b ∈ S ∧ a ∉ S <;>
    simp [hab, hba]

theorem minCutValue_nonneg {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {lam : ℝ} (hlam : IsMinCutValue w lam) :
    0 ≤ lam := by
  obtain ⟨-, S, -, -, hS⟩ := hlam
  rw [← hS]
  exact cut_nonneg hw S

theorem minCutValue_le_degree {w : V → V → ℝ}
    (hdiag : ∀ v, w v v = 0) {lam : ℝ} (hlam : IsMinCutValue w lam)
    (v : V) (hv : ({v} : Finset V) ≠ Finset.univ) :
    lam ≤ degree w v := by
  rw [← cut_singleton hdiag v]
  exact hlam.1 {v} (by simp) hv

theorem minCutValue_mono {w₁ w₂ : V → V → ℝ}
    (h : ∀ u v, w₁ u v ≤ w₂ u v) {lam₁ lam₂ : ℝ}
    (h₁ : IsMinCutValue w₁ lam₁) (h₂ : IsMinCutValue w₂ lam₂) :
    lam₁ ≤ lam₂ := by
  obtain ⟨-, S, hSne, hSprop, hS⟩ := h₂
  calc lam₁ ≤ cut w₁ S := h₁.1 S hSne hSprop
    _ ≤ cut w₂ S := cut_mono h S
    _ = lam₂ := hS

/-- Update stability: one undirected edge update of size `δ`
moves the global min-cut value by at most `|δ|`. -/
theorem minCutValue_update_abs_le (w : V → V → ℝ) (a b : V)
    (δ : ℝ) {lam lam' : ℝ} (hlam : IsMinCutValue w lam)
    (hlam' : IsMinCutValue
      (fun u v => w u v + edgeWeight a b δ u v +
        edgeWeight b a δ u v) lam') :
    |lam' - lam| ≤ |δ| := by
  have hlam1 := hlam.1
  have hlam'1 := hlam'.1
  obtain ⟨-, S, hSne, hSprop, hS⟩ := hlam
  obtain ⟨-, T, hTne, hTprop, hT⟩ := hlam'
  have hS' := hlam'1 S hSne hSprop
  have hT' := hlam1 T hTne hTprop
  rw [cut_update] at hS' hT
  have hδ1 : (if (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)
      then δ else 0) ≤ |δ| := by
    split_ifs
    · exact le_abs_self δ
    · exact abs_nonneg δ
  have hδ2 : (if (a ∈ T ∧ b ∉ T) ∨ (b ∈ T ∧ a ∉ T)
      then δ else 0) ≥ -|δ| := by
    split_ifs
    · exact neg_abs_le δ
    · simp [abs_nonneg δ]
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem scale_window (k : ℕ) (hk : 10 ≤ k) :
    k ^ 3 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      nlinarith [hn, sq_nonneg (n : ℤ)]
    calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := h1
      _ < 2 * 2 ^ n := by
        apply Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

theorem main_subcase : (10 : ℕ) ^ 3 < 2 ^ 10 := by norm_num

#print axioms cut_nonneg
#print axioms cut_empty
#print axioms cut_univ
#print axioms cut_compl
#print axioms cut_singleton
#print axioms cut_add
#print axioms cut_mono
#print axioms cut_submodular
#print axioms cut_edgeWeight
#print axioms cut_update
#print axioms minCutValue_nonneg
#print axioms minCutValue_le_degree
#print axioms minCutValue_mono
#print axioms minCutValue_update_abs_le
#print axioms scale_window
#print axioms main_subcase

end DynMincutSubcases
