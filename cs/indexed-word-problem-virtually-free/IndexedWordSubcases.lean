import Mathlib.Tactic

/-!
Non-progress subcases for `indexed-word-problem-virtually-free`,
under own explicit definitions.  The posed question -- whether
every group whose word problem is an indexed language is
virtually free (catalogue known: true for context-free languages
by Muller and Schupp; no other group with indexed word problem
is known) -- is untouched.  No indexed grammar, no
characterisation and no counterexample is proved.  What is proved
is only the elementary calculus of word problems: closure under
concatenation, inverse-reversal, conjugation and powers,
pullback along homomorphisms, the commutative permutation
shadow, a prefix pigeonhole in finite groups, and counting of
words over a finite alphabet.
-/

namespace IndexedWordSubcases

variable {G H : Type*} [Group G] [Group H]

/-- The word problem of `G`, as a set of words over the alphabet
`G` itself: words whose product is the identity. -/
def WordProblem (G : Type*) [Group G] : Set (List G) :=
  {w | w.prod = 1}

theorem nil_mem : ([] : List G) ∈ WordProblem G := by
  simp [WordProblem]

theorem singleton_mem_iff (g : G) :
    [g] ∈ WordProblem G ↔ g = 1 := by
  simp [WordProblem]

theorem append_mem {u v : List G}
    (hu : u ∈ WordProblem G) (hv : v ∈ WordProblem G) :
    u ++ v ∈ WordProblem G := by
  show (u ++ v).prod = 1
  rw [List.prod_append, hu, hv, mul_one]

theorem prod_map_inv_reverse (w : List G) :
    (w.map Inv.inv).reverse.prod = w.prod⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp [List.map_cons, List.reverse_cons, List.prod_append, ih,
        mul_inv_rev]

theorem inv_reverse_mem {w : List G} (hw : w ∈ WordProblem G) :
    (w.map Inv.inv).reverse ∈ WordProblem G := by
  show (w.map Inv.inv).reverse.prod = 1
  rw [prod_map_inv_reverse, hw, inv_one]

theorem conjugate_mem (g : G) {w : List G}
    (hw : w ∈ WordProblem G) :
    [g] ++ w ++ [g⁻¹] ∈ WordProblem G := by
  have h : w.prod = 1 := hw
  simp [WordProblem, List.prod_append, h]

theorem replicate_mem (k : ℕ) {w : List G}
    (hw : w ∈ WordProblem G) :
    (List.replicate k w).flatten ∈ WordProblem G := by
  induction k with
  | zero => simpa using nil_mem (G := G)
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      exact append_mem hw ih

theorem prod_map_hom (φ : G →* H) (w : List G) :
    (w.map φ).prod = φ w.prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

theorem map_mem_of_mem (φ : G →* H) {w : List G}
    (hw : w ∈ WordProblem G) :
    w.map φ ∈ WordProblem H := by
  show (w.map φ).prod = 1
  rw [prod_map_hom, hw, map_one]

/-- Pullback shadow: if the image word is trivial and `φ` is
injective, the original word was already trivial. -/
theorem mem_of_map_mem_of_injective (φ : G →* H)
    (hφ : Function.Injective φ) {w : List G}
    (hw : w.map φ ∈ WordProblem H) :
    w ∈ WordProblem G := by
  have h : φ w.prod = 1 := by
    rw [← prod_map_hom]; exact hw
  have : φ w.prod = φ 1 := by rw [h]; simp
  exact hφ this

/-- Subgroup shadow: a word over a subgroup is trivial in the
subgroup exactly when its image word is trivial in `G`. -/
theorem subgroup_mem_iff (K : Subgroup G) (w : List K) :
    w ∈ WordProblem K ↔ w.map K.subtype ∈ WordProblem G := by
  constructor
  · intro hw; exact map_mem_of_mem K.subtype hw
  · intro hw
    exact mem_of_map_mem_of_injective K.subtype
      (fun a b hab => Subtype.ext hab) hw

/-- Commutative shadow: in a commutative group the word problem
is invariant under permuting the letters, the reason
abelianisation kills commutators. -/
theorem perm_mem_of_comm {G : Type*} [CommGroup G]
    {u v : List G} (h : List.Perm u v) (hu : u ∈ WordProblem G) :
    v ∈ WordProblem G := by
  have hprod : u.prod = v.prod := h.prod_eq
  show v.prod = 1
  rw [← hprod]; exact hu

theorem commutator_mem_of_comm {G : Type*} [CommGroup G]
    (a b : G) : [a, b, a⁻¹, b⁻¹] ∈ WordProblem G := by
  simp [WordProblem]

/-- Prefix pigeonhole: in a finite group, among `|G| + 1`
prefix products two coincide, so some nonempty segment between
them has trivial product.  Stated at the prefix level. -/
theorem exists_prefix_collision [Fintype G] (w : List G)
    (hw : Fintype.card G < w.length + 1) :
    ∃ i j : Fin (w.length + 1), i ≠ j ∧
      (w.take i).prod = (w.take j).prod := by
  have hcard : Fintype.card (Fin (w.length + 1)) > Fintype.card G := by
    simp; omega
  obtain ⟨i, j, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (w.length + 1) => (w.take i).prod) hcard
  exact ⟨i, j, hne, hij⟩

/-- Words of length `n` over a `k`-letter alphabet number
`k ^ n`, as functions on positions. -/
theorem card_words (k n : ℕ) :
    Fintype.card (Fin n → Fin k) = k ^ n := by
  simp

theorem length_inv_reverse (w : List G) :
    (w.map Inv.inv).reverse.length = w.length := by
  simp

omit [Group G] in
theorem length_append (u v : List G) :
    (u ++ v).length = u.length + v.length :=
  List.length_append

/-- Scale arithmetic: the number of words grows at least
exponentially in the alphabet size used here, so a finite
description must compress, not enumerate. -/
theorem scale_window (n : ℕ) : 2 ^ n ≤ 4 ^ n := by
  exact Nat.pow_le_pow_left (by norm_num) n

theorem main_subcase :
    ([] : List G) ∈ WordProblem G ∧
    (∀ u v : List G, u ∈ WordProblem G → v ∈ WordProblem G →
      u ++ v ∈ WordProblem G) ∧
    (∀ w : List G, w ∈ WordProblem G →
      (w.map Inv.inv).reverse ∈ WordProblem G) ∧
    (∀ n : ℕ, 2 ^ n ≤ 4 ^ n) :=
  ⟨nil_mem, fun _ _ hu hv => append_mem hu hv,
    fun _ hw => inv_reverse_mem hw, scale_window⟩

#print axioms nil_mem
#print axioms singleton_mem_iff
#print axioms append_mem
#print axioms prod_map_inv_reverse
#print axioms inv_reverse_mem
#print axioms conjugate_mem
#print axioms replicate_mem
#print axioms prod_map_hom
#print axioms map_mem_of_mem
#print axioms mem_of_map_mem_of_injective
#print axioms subgroup_mem_iff
#print axioms perm_mem_of_comm
#print axioms commutator_mem_of_comm
#print axioms exists_prefix_collision
#print axioms card_words
#print axioms length_inv_reverse
#print axioms length_append
#print axioms scale_window
#print axioms main_subcase

end IndexedWordSubcases
