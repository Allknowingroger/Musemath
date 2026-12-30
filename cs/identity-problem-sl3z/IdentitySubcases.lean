import Mathlib.Tactic

/-!
# identity-problem-sl3z — subcases (explicitly non-progress)

Stated problem (title): can some product of given `3 × 3` integer
matrices be the identity — i.e. is the identity problem for finitely
generated subsemigroups of `SL(3, ℤ)` decidable?  Own explicit
definitions below; not claimed as a proof of the posed target.  No
decision procedure, undecidability proof, or `SL(3, ℤ)`-specific
structure is formalised; only elementary shadows: identity words in
a monoid, inverse pairs and finite order giving identity words,
conjugation and homomorphism invariance (hence reduction
obstructions), determinant obstruction, a unipotent power never
reaching the identity, and bounded-length search monotonicity.

Genuine attempt (side probe, identity122_search.py, not
formalised): breadth-first search found no identity word of length
`≤ 10` for positive elementary generators, the mixed pair
`E₁₂(1), E₂₁(-1)`, the Sanov pair `E₁₂(2), E₂₁(2)`, or diagonal
units; an inverse pair gives one at length 2 and an order-3
permutation matrix at length 3.  Among 200 random pairs of
`SL(3, ℤ)` matrices (products of four elementary factors), 60 had
an identity word of length `≤ 8`.  Mod `p` the positive elementary
semigroup does reach the identity (`E₁₂(1)^p = 1` mod `p`), so
finite-quotient obstructions alone cannot settle such cases; Sanov
word entries grow exponentially (median maximal entry `529369` at
length 20).  No algorithm and no undecidability route was found.
-/

namespace IdentityProblem

variable {G H : Type*} [Monoid G] [Monoid H]

/-- A nonempty word over the generating list `S` whose product is
the identity. -/
def HasId (S : List G) : Prop :=
  ∃ w : List G, w ≠ [] ∧ (∀ a ∈ w, a ∈ S) ∧ w.prod = 1

theorem hasId_of_one_mem {S : List G} (h : (1 : G) ∈ S) : HasId S :=
  ⟨[1], by simp, by simpa using h, by simp⟩

theorem hasId_mono {S T : List G} (hST : ∀ a ∈ S, a ∈ T)
    (h : HasId S) : HasId T := by
  obtain ⟨w, hw, hmem, hprod⟩ := h
  exact ⟨w, hw, fun a ha => hST a (hmem a ha), hprod⟩

theorem not_hasId_nil : ¬ HasId ([] : List G) := by
  rintro ⟨w, hw, hmem, -⟩
  cases w with
  | nil => exact hw rfl
  | cons a w => exact absurd (hmem a (by simp)) (by simp)

theorem hasId_of_pow_eq_one {S : List G} {a : G} {n : ℕ}
    (ha : a ∈ S) (hn : 0 < n) (h : a ^ n = 1) : HasId S := by
  refine ⟨List.replicate n a, ?_, ?_, ?_⟩
  · simp [List.replicate_eq_nil_iff, Nat.pos_iff_ne_zero.mp hn]
  · intro b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]; exact ha
  · rw [List.prod_replicate]; exact h

theorem prod_eq_pow_of_forall_eq {a : G} :
    ∀ w : List G, (∀ b ∈ w, b = a) → w.prod = a ^ w.length
  | [], _ => by simp
  | b :: w, hall => by
    have hb : b = a := hall b (by simp)
    have ih := prod_eq_pow_of_forall_eq w
      (fun c hc => hall c (List.mem_cons_of_mem b hc))
    simp [List.prod_cons, hb, ih, pow_succ']

theorem hasId_singleton_iff {a : G} :
    HasId [a] ↔ ∃ n : ℕ, 0 < n ∧ a ^ n = 1 := by
  constructor
  · rintro ⟨w, hw, hmem, hprod⟩
    have hall : ∀ b ∈ w, b = a := by
      intro b hb
      have := hmem b hb
      simpa using this
    refine ⟨w.length, ?_, ?_⟩
    · cases w with
      | nil => exact absurd rfl hw
      | cons b w => simp
    · rw [prod_eq_pow_of_forall_eq w hall] at hprod; exact hprod
  · rintro ⟨n, hn, h⟩
    exact hasId_of_pow_eq_one (by simp) hn h

/-- Homomorphic images preserve identity words; contrapositively,
if the image semigroup has no identity word, neither does the
original (the reduction-obstruction mechanism). -/
theorem hasId_map (f : G →* H) {S : List G} (h : HasId S) :
    HasId (S.map f) := by
  obtain ⟨w, hw, hmem, hprod⟩ := h
  refine ⟨w.map f, ?_, ?_, ?_⟩
  · intro hnil
    apply hw
    exact List.map_eq_nil_iff.mp hnil
  · intro b hb
    rw [List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact List.mem_map_of_mem (hmem a ha)
  · rw [← map_list_prod, hprod, map_one]

theorem not_hasId_of_not_hasId_map (f : G →* H) {S : List G}
    (h : ¬ HasId (S.map f)) : ¬ HasId S :=
  fun hS => h (hasId_map f hS)

/-- Bounded-length identity words: the finite search shadow. -/
def HasIdWithin (S : List G) (N : ℕ) : Prop :=
  ∃ w : List G, w ≠ [] ∧ w.length ≤ N ∧ (∀ a ∈ w, a ∈ S) ∧
    w.prod = 1

theorem hasIdWithin_mono {S : List G} {M N : ℕ} (hMN : M ≤ N)
    (h : HasIdWithin S M) : HasIdWithin S N := by
  obtain ⟨w, hw, hlen, hmem, hprod⟩ := h
  exact ⟨w, hw, le_trans hlen hMN, hmem, hprod⟩

theorem hasId_iff_exists_within {S : List G} :
    HasId S ↔ ∃ N : ℕ, HasIdWithin S N := by
  constructor
  · rintro ⟨w, hw, hmem, hprod⟩
    exact ⟨w.length, w, hw, le_rfl, hmem, hprod⟩
  · rintro ⟨N, w, hw, -, hmem, hprod⟩
    exact ⟨w, hw, hmem, hprod⟩

section Group
variable {K : Type*} [Group K]

theorem hasId_of_inv_mem {S : List K} {a : K}
    (ha : a ∈ S) (hainv : a⁻¹ ∈ S) : HasId S := by
  refine ⟨[a, a⁻¹], by simp, ?_, by simp⟩
  intro b hb
  simp at hb
  rcases hb with rfl | rfl
  · exact ha
  · exact hainv

theorem prod_map_conj (g : K) (w : List K) :
    (w.map (fun a => g * a * g⁻¹)).prod = g * w.prod * g⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

theorem hasId_map_conj (g : K) {S : List K} (h : HasId S) :
    HasId (S.map (fun a => g * a * g⁻¹)) := by
  obtain ⟨w, hw, hmem, hprod⟩ := h
  refine ⟨w.map (fun a => g * a * g⁻¹), ?_, ?_, ?_⟩
  · intro hnil
    exact hw (List.map_eq_nil_iff.mp hnil)
  · intro b hb
    rw [List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact List.mem_map_of_mem (hmem a ha)
  · rw [prod_map_conj, hprod]; group

end Group

section Matrices

/-- Determinant obstruction: an identity word of matrices has
determinant product `1`. -/
theorem prod_det_eq_one_of_hasId
    {S : List (Matrix (Fin 3) (Fin 3) ℤ)} (h : HasId S) :
    ∃ w : List (Matrix (Fin 3) (Fin 3) ℤ),
      w ≠ [] ∧ (∀ a ∈ w, a ∈ S) ∧ (w.map Matrix.det).prod = 1 := by
  obtain ⟨w, hw, hmem, hprod⟩ := h
  refine ⟨w, hw, hmem, ?_⟩
  have hdet : ∀ u : List (Matrix (Fin 3) (Fin 3) ℤ),
      (u.map Matrix.det).prod = Matrix.det u.prod := by
    intro u
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.det_mul]
  specialize hdet w
  rw [hdet, hprod, Matrix.det_one]

/-- The elementary unipotent `E₁₂(1)` in dimension three. -/
def elem12 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 0; 0, 1, 0; 0, 0, 1]

theorem elem12_pow (n : ℕ) :
    elem12 ^ n = !![1, (n : ℤ), 0; 0, 1, 0; 0, 0, 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elem12, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem elem12_pow_ne_one {n : ℕ} (hn : 0 < n) : elem12 ^ n ≠ 1 := by
  rw [elem12_pow]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01
  omega

theorem not_hasId_singleton_elem12 : ¬ HasId [elem12] := by
  rw [hasId_singleton_iff]
  rintro ⟨n, hn, h⟩
  exact elem12_pow_ne_one hn h

end Matrices

theorem main_subcase :
    (∀ S : List (Matrix (Fin 3) (Fin 3) ℤ),
      (1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ S → HasId S) ∧
    ¬ HasId [elem12] ∧
    (∀ (S : List (Matrix (Fin 3) (Fin 3) ℤ)) (M N : ℕ),
      M ≤ N → HasIdWithin S M → HasIdWithin S N) :=
  ⟨fun _ h => hasId_of_one_mem h, not_hasId_singleton_elem12,
   fun _ _ _ hMN h => hasIdWithin_mono hMN h⟩

#print axioms hasId_of_one_mem
#print axioms hasId_mono
#print axioms not_hasId_nil
#print axioms hasId_of_pow_eq_one
#print axioms hasId_singleton_iff
#print axioms hasId_map
#print axioms not_hasId_of_not_hasId_map
#print axioms hasIdWithin_mono
#print axioms hasId_iff_exists_within
#print axioms hasId_of_inv_mem
#print axioms prod_map_conj
#print axioms hasId_map_conj
#print axioms prod_det_eq_one_of_hasId
#print axioms elem12_pow
#print axioms elem12_pow_ne_one
#print axioms not_hasId_singleton_elem12
#print axioms main_subcase

end IdentityProblem
