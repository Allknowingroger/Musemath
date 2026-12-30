import Mathlib.Tactic

/-!
Non-progress subcases for
`g-submodular-minimization-randomized-lower-bound`, under own
explicit definitions.  The posed question -- whether randomised
algorithms for submodular function minimisation need a
superlinear number of value-oracle queries (catalogue known:
`Ω(n log n)` deterministic lower bound, Chakrabarty et al.; upper
bound `Õ(n²)`) -- is untouched.  No query lower bound, randomised
or otherwise, and no minimisation algorithm is proved.  What is
proved is only the elementary calculus around it: submodularity
is diminishing returns; modular functions are submodular, as are
sums, nonnegative scalings, complements, restrictions and
translations of submodular functions; a minimiser exists and is
locally optimal under single-element toggles; and the minimisers
form a lattice, closed under union and intersection.
-/

namespace SubmodularSubcases

open Finset

variable {α : Type*} [DecidableEq α]

/-- A set function is submodular when
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B` for all sets `A, B`. -/
def Submodular (f : Finset α → ℝ) : Prop :=
  ∀ A B : Finset α, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- Submodularity is diminishing returns: adding an element `a`
to a larger set `B` gains no more than adding it to a subset
`A ⊆ B`. -/
theorem diminishing {f : Finset α → ℝ} (hf : Submodular f)
    {A B : Finset α} (hAB : A ⊆ B) {a : α} (ha : a ∉ B) :
    f (insert a B) - f B ≤ f (insert a A) - f A := by
  have h := hf (insert a A) B
  have hunion : insert a A ∪ B = insert a B := by
    ext x
    simp only [mem_union, mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inl rfl
      · exact Or.inr (hAB hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hx
  have hinter : insert a A ∩ B = A := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxB⟩
      · exact absurd hxB ha
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hAB hx⟩
  rw [hunion, hinter] at h
  linarith

/-- Modular functions (a weight sum plus a constant) are
submodular, with equality. -/
theorem modular_submodular (w : α → ℝ) (c : ℝ) :
    Submodular (fun S => (∑ i ∈ S, w i) + c) := by
  intro A B
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  show ((∑ i ∈ A ∪ B, w i) + c) + ((∑ i ∈ A ∩ B, w i) + c) ≤
    ((∑ i ∈ A, w i) + c) + ((∑ i ∈ B, w i) + c)
  linarith

/-- Constant functions are submodular. -/
theorem const_submodular (c : ℝ) :
    Submodular (fun _ : Finset α => c) := by
  intro A B
  show c + c ≤ c + c
  exact le_refl _

/-- Sums of submodular functions are submodular. -/
theorem add_submodular {f g : Finset α → ℝ}
    (hf : Submodular f) (hg : Submodular g) :
    Submodular (fun S => f S + g S) := by
  intro A B
  have h1 := hf A B
  have h2 := hg A B
  show (f (A ∪ B) + g (A ∪ B)) + (f (A ∩ B) + g (A ∩ B)) ≤
    (f A + g A) + (f B + g B)
  linarith

/-- Nonnegative scalings of a submodular function are
submodular. -/
theorem smul_submodular {f : Finset α → ℝ} (hf : Submodular f)
    {c : ℝ} (hc : 0 ≤ c) : Submodular (fun S => c * f S) := by
  intro A B
  have h := hf A B
  show c * f (A ∪ B) + c * f (A ∩ B) ≤ c * f A + c * f B
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- Adding a modular perturbation preserves submodularity. -/
theorem add_modular_submodular {f : Finset α → ℝ}
    (hf : Submodular f) (w : α → ℝ) (c : ℝ) :
    Submodular (fun S => f S + ((∑ i ∈ S, w i) + c)) :=
  add_submodular hf (modular_submodular w c)

/-- The complement function `S ↦ f Sᶜ` of a submodular function
is submodular. -/
theorem compl_submodular [Fintype α] {f : Finset α → ℝ} (hf : Submodular f) :
    Submodular (fun S => f Sᶜ) := by
  intro A B
  have h := hf Aᶜ Bᶜ
  have hunion : Aᶜ ∪ Bᶜ = (A ∩ B)ᶜ := by
    rw [Finset.compl_inter]
  have hinter : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by
    rw [Finset.compl_union]
  rw [hunion, hinter] at h
  show f (A ∪ B)ᶜ + f (A ∩ B)ᶜ ≤ f Aᶜ + f Bᶜ
  linarith

/-- Restricting to a fixed set `T`, `S ↦ f (S ∩ T)`, preserves
submodularity. -/
theorem inter_submodular {f : Finset α → ℝ} (hf : Submodular f)
    (T : Finset α) : Submodular (fun S => f (S ∩ T)) := by
  intro A B
  have h := hf (A ∩ T) (B ∩ T)
  have hunion : (A ∩ T) ∪ (B ∩ T) = (A ∪ B) ∩ T := by
    ext x; simp only [mem_inter, mem_union]; tauto
  have hinter : (A ∩ T) ∩ (B ∩ T) = (A ∩ B) ∩ T := by
    ext x; simp only [mem_inter]; tauto
  rw [hunion, hinter] at h
  show f ((A ∪ B) ∩ T) + f ((A ∩ B) ∩ T) ≤ f (A ∩ T) + f (B ∩ T)
  exact h

/-- Translating by a fixed set `T`, `S ↦ f (S ∪ T)`, preserves
submodularity. -/
theorem union_submodular {f : Finset α → ℝ} (hf : Submodular f)
    (T : Finset α) : Submodular (fun S => f (S ∪ T)) := by
  intro A B
  have h := hf (A ∪ T) (B ∪ T)
  have hunion : (A ∪ T) ∪ (B ∪ T) = (A ∪ B) ∪ T := by
    ext x; simp only [mem_union]; tauto
  have hinter : (A ∪ T) ∩ (B ∪ T) = (A ∩ B) ∪ T := by
    ext x; simp only [mem_inter, mem_union]; tauto
  rw [hunion, hinter] at h
  show f ((A ∪ B) ∪ T) + f ((A ∩ B) ∪ T) ≤ f (A ∪ T) + f (B ∪ T)
  exact h

omit [DecidableEq α] in
/-- A minimiser of any set function on a finite ground set
exists. -/
theorem exists_minimizer [Fintype α] (f : Finset α → ℝ) :
    ∃ S : Finset α, ∀ T : Finset α, f S ≤ f T := by
  obtain ⟨S, -, hS⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Finset α)) f
    ⟨∅, Finset.mem_univ ∅⟩
  exact ⟨S, fun T => hS T (Finset.mem_univ T)⟩

/-- Toggling one element: remove it if present, add it if
absent. -/
def toggle (S : Finset α) (a : α) : Finset α :=
  if a ∈ S then S \ {a} else insert a S

/-- A global minimiser is locally optimal: no single-element
toggle improves it. -/
theorem local_opt_of_minimizer {f : Finset α → ℝ}
    {S : Finset α} (hS : ∀ T, f S ≤ f T) (a : α) :
    f S ≤ f (toggle S a) :=
  hS _

/-- The union of two minimisers of a submodular function is a
minimiser. -/
theorem union_minimizer {f : Finset α → ℝ} (hf : Submodular f)
    {A B : Finset α} (hA : ∀ T, f A ≤ f T) (hB : ∀ T, f B ≤ f T) :
    ∀ T, f (A ∪ B) ≤ f T := by
  have h := hf A B
  have h1 : f A ≤ f (A ∪ B) := hA _
  have h2 : f A ≤ f (A ∩ B) := hA _
  have hAB : f A = f B := le_antisymm (hA B) (hB A)
  intro T
  have hT : f A ≤ f T := hA T
  linarith

/-- The intersection of two minimisers of a submodular function
is a minimiser. -/
theorem inter_minimizer {f : Finset α → ℝ} (hf : Submodular f)
    {A B : Finset α} (hA : ∀ T, f A ≤ f T) (hB : ∀ T, f B ≤ f T) :
    ∀ T, f (A ∩ B) ≤ f T := by
  have h := hf A B
  have h1 : f A ≤ f (A ∪ B) := hA _
  have h2 : f A ≤ f (A ∩ B) := hA _
  have hAB : f A = f B := le_antisymm (hA B) (hB A)
  intro T
  have hT : f A ≤ f T := hA T
  linarith

/-- Hence there are a smallest and a largest minimiser in the
pairwise sense: from any two minimisers one can pass to a
minimiser contained in both and one containing both. -/
theorem exists_minimizers_le_and_ge {f : Finset α → ℝ}
    (hf : Submodular f) {A B : Finset α}
    (hA : ∀ T, f A ≤ f T) (hB : ∀ T, f B ≤ f T) :
    (∃ S, (∀ T, f S ≤ f T) ∧ S ⊆ A ∧ S ⊆ B) ∧
      ∃ S, (∀ T, f S ≤ f T) ∧ A ⊆ S ∧ B ⊆ S :=
  ⟨⟨A ∩ B, inter_minimizer hf hA hB,
      Finset.inter_subset_left, Finset.inter_subset_right⟩,
    ⟨A ∪ B, union_minimizer hf hA hB,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩

omit [DecidableEq α] in
/-- The number of candidate sets is `2 ^ n` on an `n`-element
ground set: brute-force enumeration is exponential, which is
the whole point of the query question. -/
theorem card_candidates [Fintype α] :
    Fintype.card (Finset α) = 2 ^ Fintype.card α :=
  Fintype.card_finset

/-- Scale arithmetic: `n log₂ n ≤ n²`, so the catalogue's
deterministic lower-bound scale sits below its upper-bound
scale. -/
theorem scale_window (n : ℕ) : n * Nat.log2 n ≤ n * n := by
  apply Nat.mul_le_mul_left
  exact Nat.log2_le_self n

/-- Main subcase: diminishing returns, existence of a locally
optimal minimiser, and the minimiser lattice, for any
submodular function. -/
theorem main_subcase [Fintype α] {f : Finset α → ℝ} (hf : Submodular f) :
    (∀ A B : Finset α, A ⊆ B → ∀ a : α, a ∉ B →
      f (insert a B) - f B ≤ f (insert a A) - f A) ∧
    (∃ S : Finset α, (∀ T, f S ≤ f T) ∧
      ∀ a : α, f S ≤ f (toggle S a)) ∧
    (∀ A B : Finset α, (∀ T, f A ≤ f T) → (∀ T, f B ≤ f T) →
      (∀ T, f (A ∪ B) ≤ f T) ∧ ∀ T, f (A ∩ B) ≤ f T) := by
  refine ⟨fun A B hAB a ha => diminishing hf hAB ha, ?_,
    fun A B hA hB => ⟨union_minimizer hf hA hB,
      inter_minimizer hf hA hB⟩⟩
  obtain ⟨S, hS⟩ := exists_minimizer f
  exact ⟨S, hS, fun a => local_opt_of_minimizer hS a⟩

#print axioms diminishing
#print axioms modular_submodular
#print axioms const_submodular
#print axioms add_submodular
#print axioms smul_submodular
#print axioms add_modular_submodular
#print axioms compl_submodular
#print axioms inter_submodular
#print axioms union_submodular
#print axioms exists_minimizer
#print axioms local_opt_of_minimizer
#print axioms union_minimizer
#print axioms inter_minimizer
#print axioms exists_minimizers_le_and_ge
#print axioms card_candidates
#print axioms scale_window
#print axioms main_subcase

end SubmodularSubcases
