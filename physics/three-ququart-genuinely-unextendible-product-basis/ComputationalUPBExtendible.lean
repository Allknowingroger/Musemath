import Mathlib.Tactic

/-!
# Computational 24-families of three ququarts are extendible

Explicitly non-progress subcase of
`three-ququart-genuinely-unextendible-product-basis`: whether 24
pairwise orthogonal product vectors in `ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴` can form a
genuinely unextendible product basis is untouched.

What is proved here, modelling the three-ququart space as functions
`Fin 4 × Fin 4 × Fin 4 → ℂ`: computational product-basis vectors are
nonzero, are triple products (and products across each of the three
cuts `A|BC`, `B|CA`, `C|AB`), and are pairwise orthogonal for distinct
triples.  Hence any family of 24 computational product states is
extendible across every cut: `24 < 64`, so some computational triple
is unrepresented, and its product-basis vector is a nonzero product
vector across every cut orthogonal to all 24 states.
-/

namespace ThreeQuquartUPB

/-- Computational-basis index for three ququarts. -/
abbrev Idx := Fin 4 × Fin 4 × Fin 4

/-- The three-ququart space, modelled as functions on `Idx`. -/
abbrev Vec := Idx → ℂ

/-- Standard Hermitian inner product, linear in the second argument. -/
noncomputable def inner (v w : Vec) : ℂ :=
  ∑ p, (starRingEnd ℂ) (v p) * w p

/-- Triple product vector `a ⊗ b ⊗ c`. -/
def prodVec (a b c : Fin 4 → ℂ) : Vec :=
  fun p => a p.1 * b p.2.1 * c p.2.2

/-- Product across the cut `A | BC`. -/
def cutA (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ) : Vec :=
  fun p => u p.1 * w p.2

/-- Product across the cut `B | CA`. -/
def cutB (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ) : Vec :=
  fun p => u p.2.1 * w (p.2.2, p.1)

/-- Product across the cut `C | AB`. -/
def cutC (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ) : Vec :=
  fun p => u p.2.2 * w (p.1, p.2.1)

/-- Computational product-basis vector at the triple `t`. -/
def basisVec (t : Idx) : Vec :=
  prodVec (Pi.single t.1 1) (Pi.single t.2.1 1) (Pi.single t.2.2 1)

theorem basisVec_apply (t p : Idx) :
    basisVec t p = if p = t then 1 else 0 := by
  by_cases h : p = t
  · subst h
    simp [basisVec, prodVec]
  · have : p.1 ≠ t.1 ∨ p.2.1 ≠ t.2.1 ∨ p.2.2 ≠ t.2.2 := by
      by_contra hc
      push Not at hc
      exact h (Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2))
    simp only [basisVec, prodVec, Pi.single_apply]
    rcases this with h1 | h1 | h1 <;> simp [h, h1]

theorem basisVec_ne_zero (t : Idx) : basisVec t ≠ 0 := by
  intro h
  have := congrFun h t
  simp [basisVec_apply] at this

theorem basisVec_prod (t : Idx) :
    ∃ a b c : Fin 4 → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      basisVec t = prodVec a b c := by
  refine ⟨Pi.single t.1 1, Pi.single t.2.1 1, Pi.single t.2.2 1,
    ?_, ?_, ?_, rfl⟩
  · intro h; have := congrFun h t.1; simp at this
  · intro h; have := congrFun h t.2.1; simp at this
  · intro h; have := congrFun h t.2.2; simp at this

theorem basisVec_cutA (t : Idx) :
    ∃ u : Fin 4 → ℂ, ∃ w : Fin 4 × Fin 4 → ℂ,
      u ≠ 0 ∧ w ≠ 0 ∧ basisVec t = cutA u w := by
  refine ⟨Pi.single t.1 1, Pi.single t.2 1, ?_, ?_, ?_⟩
  · intro h; have := congrFun h t.1; simp at this
  · intro h; have := congrFun h t.2; simp at this
  · funext p
    rw [basisVec_apply]
    simp only [cutA, Pi.single_apply]
    by_cases h1 : p.1 = t.1 <;> by_cases h2 : p.2 = t.2 <;> simp [h1, h2]
    · exact Prod.ext h1 h2
    · intro h; exact h2 (congrArg Prod.snd h)
    · intro h; exact h1 (congrArg Prod.fst h)
    · intro h; exact h1 (congrArg Prod.fst h)

theorem basisVec_cutB (t : Idx) :
    ∃ u : Fin 4 → ℂ, ∃ w : Fin 4 × Fin 4 → ℂ,
      u ≠ 0 ∧ w ≠ 0 ∧ basisVec t = cutB u w := by
  refine ⟨Pi.single t.2.1 1, Pi.single (t.2.2, t.1) 1, ?_, ?_, ?_⟩
  · intro h; have := congrFun h t.2.1; simp at this
  · intro h; have := congrFun h (t.2.2, t.1); simp at this
  · funext p
    rw [basisVec_apply]
    simp only [cutB, Pi.single_apply]
    by_cases h1 : p.2.1 = t.2.1 <;>
      by_cases h2 : (p.2.2, p.1) = (t.2.2, t.1) <;> simp [h1, h2]
    · simp only [Prod.mk.injEq] at h2
      exact Prod.ext h2.2 (Prod.ext h1 h2.1)
    · intro h; apply h2
      simp only [Prod.mk.injEq]
      exact ⟨congrArg (fun q => q.2.2) h, congrArg Prod.fst h⟩
    · intro h; exact h1 (congrArg (fun q => q.2.1) h)
    · intro h; exact h1 (congrArg (fun q => q.2.1) h)

theorem basisVec_cutC (t : Idx) :
    ∃ u : Fin 4 → ℂ, ∃ w : Fin 4 × Fin 4 → ℂ,
      u ≠ 0 ∧ w ≠ 0 ∧ basisVec t = cutC u w := by
  refine ⟨Pi.single t.2.2 1, Pi.single (t.1, t.2.1) 1, ?_, ?_, ?_⟩
  · intro h; have := congrFun h t.2.2; simp at this
  · intro h; have := congrFun h (t.1, t.2.1); simp at this
  · funext p
    rw [basisVec_apply]
    simp only [cutC, Pi.single_apply]
    by_cases h1 : p.2.2 = t.2.2 <;>
      by_cases h2 : (p.1, p.2.1) = (t.1, t.2.1) <;> simp [h1, h2]
    · simp only [Prod.mk.injEq] at h2
      exact Prod.ext h2.1 (Prod.ext h2.2 h1)
    · intro h; apply h2
      simp only [Prod.mk.injEq]
      exact ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h⟩
    · intro h; exact h1 (congrArg (fun q => q.2.2) h)
    · intro h; exact h1 (congrArg (fun q => q.2.2) h)

theorem inner_basisVec (s t : Idx) :
    inner (basisVec s) (basisVec t) = if s = t then 1 else 0 := by
  rw [inner]
  by_cases h : s = t
  · subst h
    rw [if_pos rfl]
    rw [Finset.sum_eq_single s]
    · simp [basisVec_apply]
    · intro p _ hp
      simp [basisVec_apply, hp]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = s
    · subst hp
      simp [basisVec_apply, h]
    · simp [basisVec_apply, hp]

theorem basisVec_orthogonal {s t : Idx} (h : s ≠ t) :
    inner (basisVec s) (basisVec t) = 0 := by
  rw [inner_basisVec, if_neg h]

/-- Some computational triple is unrepresented by any 24-family. -/
theorem exists_unrepresented (s : Fin 24 → Idx) :
    ∃ t : Idx, ∀ i, s i ≠ t := by
  by_contra hc
  push Not at hc
  have hsurj : Function.Surjective s := by
    intro t
    obtain ⟨i, hi⟩ := hc t
    exact ⟨i, hi⟩
  have hcard := Fintype.card_le_of_surjective s hsurj
  simp [Fintype.card_prod] at hcard

/-- Every family of 24 computational product states is extendible:
there is a nonzero vector, a product across every cut, orthogonal to
all 24 states. -/
theorem computational_family_extendible (s : Fin 24 → Idx) :
    ∃ t : Idx, basisVec t ≠ 0 ∧
      (∃ a b c : Fin 4 → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
        basisVec t = prodVec a b c) ∧
      (∃ u : Fin 4 → ℂ, ∃ w : Fin 4 × Fin 4 → ℂ,
        u ≠ 0 ∧ w ≠ 0 ∧ basisVec t = cutA u w) ∧
      (∃ u : Fin 4 → ℂ, ∃ w : Fin 4 × Fin 4 → ℂ,
        u ≠ 0 ∧ w ≠ 0 ∧ basisVec t = cutB u w) ∧
      (∃ u : Fin 4 → ℂ, ∃ w : Fin 4 × Fin 4 → ℂ,
        u ≠ 0 ∧ w ≠ 0 ∧ basisVec t = cutC u w) ∧
      ∀ i, inner (basisVec (s i)) (basisVec t) = 0 := by
  obtain ⟨t, ht⟩ := exists_unrepresented s
  exact ⟨t, basisVec_ne_zero t, basisVec_prod t, basisVec_cutA t,
    basisVec_cutB t, basisVec_cutC t,
    fun i => basisVec_orthogonal (ht i)⟩

end ThreeQuquartUPB

#print axioms ThreeQuquartUPB.basisVec_ne_zero
#print axioms ThreeQuquartUPB.basisVec_prod
#print axioms ThreeQuquartUPB.basisVec_cutA
#print axioms ThreeQuquartUPB.basisVec_cutB
#print axioms ThreeQuquartUPB.basisVec_cutC
#print axioms ThreeQuquartUPB.inner_basisVec
#print axioms ThreeQuquartUPB.exists_unrepresented
#print axioms ThreeQuquartUPB.computational_family_extendible
