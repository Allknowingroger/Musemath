import Mathlib.Tactic

/-!
# DNA GC/RC code subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`dna-code-gc-rc-6-3-3` (more than 43 DNA barcodes of length 6 at
distance 3; catalogue known: a code with 43 words, upper bound 55).
Letters are `Fin 4` with `0 = A`, `1 = C`, `2 = G`, `3 = T`, so the
GC letters are `1` and `2` and complementation is `c ↦ 3 - c`.
These are elementary subcases only: Hamming distance basics, the
reverse-complement involution and its effect on GC content and
distance, a puncturing bound, disjoint radius-one balls, and scale
arithmetic.  They do not exhibit a 44-word code or improve either
bound; the posed problem is untouched.
-/

namespace DnaCodeSubcases

/-- A DNA word of length six. -/
abbrev Word := Fin 6 → Fin 4

/-- Base complementation: A↔T, C↔G. -/
def comp (c : Fin 4) : Fin 4 := ⟨3 - c.val, by have := c.isLt; omega⟩

/-- Reverse complement of a word. -/
def rc (w : Word) : Word := fun i => comp (w (Fin.rev i))

/-- Hamming distance. -/
def ham (a b : Word) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

/-- GC content: number of C/G letters. -/
def gc (w : Word) : ℕ :=
  (Finset.univ.filter fun i => w i = 1 ∨ w i = 2).card

theorem comp_comp (c : Fin 4) : comp (comp c) = c := by
  fin_cases c <;> rfl

theorem comp_gc_iff (c : Fin 4) :
    (comp c = 1 ∨ comp c = 2) ↔ (c = 1 ∨ c = 2) := by
  fin_cases c <;> decide

theorem rc_rc (w : Word) : rc (rc w) = w := by
  funext i
  simp [rc, Fin.rev_rev, comp_comp]

theorem ham_self (a : Word) : ham a a = 0 := by
  simp [ham]

theorem ham_comm (a b : Word) : ham a b = ham b a := by
  unfold ham
  congr 1
  ext i
  simp [ne_comm]

theorem ham_le_six (a b : Word) : ham a b ≤ 6 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = 6 := by simp

theorem ham_eq_zero_iff (a b : Word) : ham a b = 0 ↔ a = b := by
  constructor
  · intro h
    funext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by
      simp [hi]
    have hpos : 0 < ham a b := Finset.card_pos.mpr ⟨i, this⟩
    omega
  · intro h; subst h; exact ham_self a

theorem ham_triangle (a b c : Word) : ham a c ≤ ham a b + ham b c := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ c i).card
      ≤ ((Finset.univ.filter fun i => a i ≠ b i) ∪
          (Finset.univ.filter fun i => b i ≠ c i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hi ⊢
        by_cases h : a i = b i
        · right; rw [← h]; exact hi
        · left; exact h
    _ ≤ (Finset.univ.filter fun i => a i ≠ b i).card +
          (Finset.univ.filter fun i => b i ≠ c i).card :=
        Finset.card_union_le _ _

/-- GC content is preserved by reverse complementation, since
complementation swaps C with G and A with T. -/
theorem gc_rc_eq (w : Word) : gc (rc w) = gc w := by
  unfold gc rc
  apply Finset.card_bij (fun i _ => Fin.rev i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (comp_gc_iff (w (Fin.rev i))).mp hi
  · intro i _ j _ hij
    have := congrArg Fin.rev hij
    simpa [Fin.rev_rev] using this
  · intro j hj
    refine ⟨Fin.rev j, ?_, by simp [Fin.rev_rev]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [Fin.rev_rev]
    exact (comp_gc_iff (w j)).mpr hj

theorem gc_rc_of_gc_eq_three {w : Word} (h : gc w = 3) : gc (rc w) = 3 := by
  rw [gc_rc_eq, h]

/-- Reverse complementation is a Hamming isometry. -/
theorem ham_rc_rc (a b : Word) : ham (rc a) (rc b) = ham a b := by
  unfold ham rc
  apply Finset.card_bij (fun i _ => Fin.rev i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hcon
    apply hi
    rw [hcon]
  · intro i _ j _ hij
    have := congrArg Fin.rev hij
    simpa [Fin.rev_rev] using this
  · intro j hj
    refine ⟨Fin.rev j, ?_, by simp [Fin.rev_rev]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [Fin.rev_rev]
    intro hcon
    apply hj
    rw [← comp_comp (a j), ← comp_comp (b j), hcon]

/-- Self reverse-complement distance at least three forces a word to
differ from its reverse complement (no palindromic codeword). -/
theorem ne_rc_of_ham_ge_three {w : Word} (h : 3 ≤ ham w (rc w)) :
    w ≠ rc w := by
  intro hcon
  rw [← hcon, ham_self] at h
  omega

/-- Words agreeing on the first five coordinates are at distance
at most one. -/
theorem ham_le_one_of_agree_five {a b : Word}
    (h : ∀ i : Fin 5, a (Fin.castSucc i) = b (Fin.castSucc i)) :
    ham a b ≤ 1 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ ({5} : Finset (Fin 6)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_singleton]
        by_contra hne
        have hlt : i.val < 5 := by
          have h6 := i.isLt
          rcases lt_or_ge i.val 5 with h | h
          · exact h
          · interval_cases hiv : i.val
            exact absurd (Fin.ext hiv) hne
        have hi' : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        exact hi (hi' ▸ h ⟨i.val, hlt⟩)
    _ = 1 := Finset.card_singleton 5

/-- Puncturing bound: a code of length six and distance at least
three has at most `4 ^ 5 = 1024` words, since deleting the last
coordinate is injective on it. -/
theorem card_le_of_pairwise_ham_ge_three {C : Finset Word}
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ ham a b) :
    C.card ≤ 1024 := by
  calc C.card ≤ (Finset.univ : Finset (Fin 5 → Fin 4)).card := by
        apply Finset.card_le_card_of_injOn
          (fun w i => w (Fin.castSucc i))
        · intro w _; exact Finset.mem_univ _
        · intro a ha b hb hab
          by_contra hne
          have h3 := hC a ha b hb hne
          have h1 := ham_le_one_of_agree_five (a := a) (b := b)
            (fun i => congrFun hab i)
          omega
    _ = 1024 := by simp [Finset.card_univ]

/-- Radius-one balls around codewords at distance at least three
are disjoint: the sphere-packing shadow. -/
theorem ball_disjoint {a b : Word} (h : 3 ≤ ham a b) :
    Disjoint (Finset.univ.filter fun w => ham a w ≤ 1)
      (Finset.univ.filter fun w => ham b w ≤ 1) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  have htri := ham_triangle a w b
  rw [ham_comm w b] at htri
  omega

/-- A code closed under reverse complementation has the same size
as its image; with the self-RC distance condition no codeword is
fixed by `rc`. -/
theorem card_image_rc (C : Finset Word) :
    (C.image rc).card = C.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  have := congrArg rc hab
  rwa [rc_rc, rc_rc] at this

/-- Scale arithmetic: known 43, target 44, upper bound 55;
sphere packing `19 * 44 ≤ 4 ^ 6` does not obstruct 44, and the
GC-content-3 words number `C(6,3) * 2 ^ 3 * 2 ^ 3 = 1280`. -/
theorem scale_window :
    43 < 44 ∧ 44 ≤ 55 ∧ 19 * 44 ≤ 4 ^ 6 ∧
      Nat.choose 6 3 * 2 ^ 3 * 2 ^ 3 = 1280 ∧
      (1088 : ℕ) ≤ 1280 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩

theorem main_subcase :
    (∀ a b c : Word, ham a c ≤ ham a b + ham b c) ∧
    (∀ w : Word, gc (rc w) = gc w) ∧
    (∀ C : Finset Word,
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ ham a b) → C.card ≤ 1024) ∧
    43 < 44 ∧ 44 ≤ 55 := by
  exact ⟨fun a b c => ham_triangle a b c, gc_rc_eq,
    fun _ hC => card_le_of_pairwise_ham_ge_three hC,
    scale_window.1, scale_window.2.1⟩

end DnaCodeSubcases

#print axioms DnaCodeSubcases.comp_comp
#print axioms DnaCodeSubcases.comp_gc_iff
#print axioms DnaCodeSubcases.rc_rc
#print axioms DnaCodeSubcases.ham_self
#print axioms DnaCodeSubcases.ham_comm
#print axioms DnaCodeSubcases.ham_le_six
#print axioms DnaCodeSubcases.ham_eq_zero_iff
#print axioms DnaCodeSubcases.ham_triangle
#print axioms DnaCodeSubcases.gc_rc_eq
#print axioms DnaCodeSubcases.gc_rc_of_gc_eq_three
#print axioms DnaCodeSubcases.ham_rc_rc
#print axioms DnaCodeSubcases.ne_rc_of_ham_ge_three
#print axioms DnaCodeSubcases.ham_le_one_of_agree_five
#print axioms DnaCodeSubcases.card_le_of_pairwise_ham_ge_three
#print axioms DnaCodeSubcases.ball_disjoint
#print axioms DnaCodeSubcases.card_image_rc
#print axioms DnaCodeSubcases.scale_window
#print axioms DnaCodeSubcases.main_subcase
