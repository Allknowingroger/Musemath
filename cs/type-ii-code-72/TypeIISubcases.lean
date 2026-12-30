import Mathlib.Tactic

/-!
# Binary self-dual `[72,36,16]` code — subcases
(explicitly non-progress)

Stated problem: does a binary self-dual code of length `72`,
dimension `36` and minimum distance `16` (an extremal Type II
code) exist?

This file uses its own explicit definitions (Boolean words,
Hamming weight, parity of the support intersection).  It is
**not** claimed as a proof of the posed target: existence or
non-existence of a `[72,36,16]` code is untouched.

Genuine attempt (side probes, not formalised): the Gleason
weight-enumerator conditions `A₀ = 1`, `A₄ = A₈ = A₁₂ = 0` at
length `72` leave a positive-dimensional solution space, so
they give no contradiction; neighbouring self-dual codes were
annealed from nine `[8,4,4]` blocks and a MILP minimum-weight
search on a randomised neighbour found a weight-`12` word
(time limit reached, optimality not proved).  No `[72,36,16]`
code and no non-existence route found.

Proved here: the weight of an xor in terms of the weights and
the support intersection; self-orthogonality forces even
weight and even intersections; doubly-even weights are
preserved under xor of orthogonal words; complement weight;
the weight restrictions a `[72,36,16]` doubly-even code
containing the all-ones word would satisfy; and the
`[8,4,4]` generator rows are pairwise orthogonal with
doubly-even weights.
-/

namespace TypeIISubcases

open Finset

/-- Hamming weight of a Boolean word. -/
def wt {n : ℕ} (c : Fin n → Bool) : ℕ :=
  (univ.filter fun i => c i).card

/-- Size of the intersection of the supports. -/
def inter {n : ℕ} (c d : Fin n → Bool) : ℕ :=
  (univ.filter fun i => c i && d i).card

/-- Orthogonality: even support intersection. -/
def Orth {n : ℕ} (c d : Fin n → Bool) : Prop :=
  Even (inter c d)

theorem wt_zero {n : ℕ} : wt (fun _ : Fin n => false) = 0 := by
  simp [wt]

theorem wt_ones {n : ℕ} : wt (fun _ : Fin n => true) = n := by
  simp [wt]

private theorem card_filter_eq_sum {n : ℕ} (p : Fin n → Bool) :
    (univ.filter fun i => p i).card = ∑ i, (if p i then 1 else 0) := by
  rw [Finset.card_filter]

theorem wt_compl {n : ℕ} (c : Fin n → Bool) :
    wt (fun i => !c i) = n - wt c := by
  have h : wt (fun i => !c i) + wt c = n := by
    unfold wt
    rw [card_filter_eq_sum, card_filter_eq_sum, ← Finset.sum_add_distrib]
    trans ∑ _x : Fin n, 1
    · apply Finset.sum_congr rfl
      intro i _
      cases c i <;> simp
    · simp
  omega

theorem wt_xor_add {n : ℕ} (c d : Fin n → Bool) :
    wt (fun i => xor (c i) (d i)) + 2 * inter c d = wt c + wt d := by
  unfold wt inter
  rw [card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum,
    card_filter_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases c i <;> cases d i <;> simp

theorem inter_self {n : ℕ} (c : Fin n → Bool) : inter c c = wt c := by
  unfold inter wt
  congr 1
  ext i
  simp

theorem even_wt_of_orth_self {n : ℕ} {c : Fin n → Bool}
    (h : Orth c c) : Even (wt c) := by
  unfold Orth at h
  rwa [inter_self] at h

theorem four_dvd_wt_xor {n : ℕ} {c d : Fin n → Bool}
    (hc : 4 ∣ wt c) (hd : 4 ∣ wt d) (h : Orth c d) :
    4 ∣ wt (fun i => xor (c i) (d i)) := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hd
  obtain ⟨e, he⟩ := h
  have hsum := wt_xor_add c d
  rw [ha, hb, he] at hsum
  use a + b - e
  omega

theorem wt_xor_ones {n : ℕ} (c : Fin n → Bool) :
    wt (fun i => xor (c i) true) = n - wt c := by
  have : (fun i => xor (c i) true) = (fun i => !c i) := by
    funext i
    cases c i <;> rfl
  rw [this, wt_compl]

/-- Weight restrictions for a hypothetical extremal Type II
code of length 72 containing the all-ones word: every word is
zero, all-ones, or has doubly-even weight between 16 and 56. -/
theorem extremal72_weights {C : Finset (Fin 72 → Bool)}
    (hclosed : ∀ c ∈ C, ∀ d ∈ C, (fun i => xor (c i) (d i)) ∈ C)
    (hones : (fun _ : Fin 72 => true) ∈ C)
    (hde : ∀ c ∈ C, 4 ∣ wt c)
    (hmin : ∀ c ∈ C, c ≠ (fun _ => false) → 16 ≤ wt c)
    {c : Fin 72 → Bool} (hc : c ∈ C) :
    c = (fun _ => false) ∨ c = (fun _ => true) ∨
      (16 ≤ wt c ∧ wt c ≤ 56 ∧ 4 ∣ wt c) := by
  by_cases h0 : c = (fun _ => false)
  · exact Or.inl h0
  by_cases h1 : c = (fun _ => true)
  · exact Or.inr (Or.inl h1)
  right; right
  refine ⟨hmin c hc h0, ?_, hde c hc⟩
  have hcomp := hclosed c hc _ hones
  have hne : (fun i => xor (c i) true) ≠ (fun _ => false) := by
    intro hcontra
    apply h1
    funext i
    have hi := congrFun hcontra i
    cases hci : c i <;> simp [hci] at hi ⊢
  have := hmin _ hcomp hne
  rw [wt_xor_ones] at this
  omega

/-- Generator rows of the extended Hamming `[8,4,4]` code. -/
def row8 : Fin 4 → (Fin 8 → Bool)
  | 0 => fun i => decide (i.val < 4)
  | 1 => fun i => decide (i.val % 4 < 2)
  | 2 => fun i => decide (i.val % 2 = 0)
  | _ => fun _ => true

theorem row8_weights : ∀ j, 4 ∣ wt (row8 j) := by decide +kernel

theorem row8_orth : ∀ j k, Orth (row8 j) (row8 k) := by
  intro j k
  fin_cases j <;> fin_cases k <;> unfold Orth <;> decide +kernel

theorem main_subcase :
    (∀ {n : ℕ} {c d : Fin n → Bool}, 4 ∣ wt c → 4 ∣ wt d →
      Orth c d → 4 ∣ wt (fun i => xor (c i) (d i))) ∧
    (∀ j, 4 ∣ wt (row8 j)) ∧ (∀ j k, Orth (row8 j) (row8 k)) :=
  ⟨fun hc hd h => four_dvd_wt_xor hc hd h, row8_weights, row8_orth⟩

#print axioms wt_xor_add
#print axioms even_wt_of_orth_self
#print axioms four_dvd_wt_xor
#print axioms wt_compl
#print axioms extremal72_weights
#print axioms row8_weights
#print axioms row8_orth
#print axioms main_subcase

end TypeIISubcases
