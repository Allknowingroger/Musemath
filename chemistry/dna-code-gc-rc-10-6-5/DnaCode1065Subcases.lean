import Mathlib.Tactic

/-!
# DNA GC/RC code length-ten distance-six subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`dna-code-gc-rc-10-6-5` (more than 64 DNA barcodes of length 10 at
distance 6).  Assumed reading, disclosed and not verified against
the brief (desk `steps_paused`, no lease): GC content exactly 5,
Hamming distance at least 6 pairwise and against every reverse
complement including itself.  Letters are `Fin 4` with `0 = A`,
`1 = C`, `2 = G`, `3 = T`, so GC letters are `1` and `2` and
complementation is `c ↦ 3 - c`.

Elementary subcases only: Hamming basics, reverse-complement
involution and isometry, GC preservation, complement word at
distance ten, the even-length phenomenon (self-RC distance is
even, so `≥ 6` excludes exactly `0`, `2` and `4`), a word and its
reverse complement cannot both lie in such a code, the code and
its reverse-complement image are disjoint so their union doubles
the size, a five-coordinate puncturing bound, disjoint radius-two
balls, and scale arithmetic.  No 65-word code is exhibited and
impossibility is not proved; the posed problem is untouched.
-/

namespace DnaCode1065Subcases

abbrev Word := Fin 10 → Fin 4

def comp (c : Fin 4) : Fin 4 := ⟨3 - c.val, by have := c.isLt; omega⟩

def rc (w : Word) : Word := fun i => comp (w (Fin.rev i))

def compWord (w : Word) : Word := fun i => comp (w i)

def ham (a b : Word) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

def gc (w : Word) : ℕ :=
  (Finset.univ.filter fun i => w i = 1 ∨ w i = 2).card

theorem comp_comp (c : Fin 4) : comp (comp c) = c := by
  fin_cases c <;> rfl

theorem comp_ne_self (c : Fin 4) : comp c ≠ c := by
  fin_cases c <;> decide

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

theorem ham_le_ten (a b : Word) : ham a b ≤ 10 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = 10 := by simp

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

theorem gc_compWord_eq (w : Word) : gc (compWord w) = gc w := by
  unfold gc compWord
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact comp_gc_iff (w i)

theorem ham_compWord (w : Word) : ham w (compWord w) = 10 := by
  unfold ham compWord
  rw [Finset.filter_true_of_mem]
  · simp
  · intro i _
    exact fun h => comp_ne_self (w i) h.symm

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

/-- GC indicator of one letter. -/
def gcInd (c : Fin 4) : ℕ := if c = 1 ∨ c = 2 then 1 else 0

theorem gc_eq_sum (w : Word) : gc w = ∑ i : Fin 10, gcInd (w i) := by
  unfold gc gcInd
  rw [Finset.card_filter]

/-- GC content five in length ten leaves exactly five AT letters. -/
theorem at_count_of_gc_eq_five {w : Word} (h : gc w = 5) :
    (Finset.univ.filter fun i => ¬ (w i = 1 ∨ w i = 2)).card = 5 := by
  have hsum : (Finset.univ.filter fun i => w i = 1 ∨ w i = 2).card +
      (Finset.univ.filter fun i => ¬ (w i = 1 ∨ w i = 2)).card = 10 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  unfold gc at h
  omega

def mismatch (w : Word) (i : Fin 10) : ℕ :=
  if w i ≠ rc w i then 1 else 0

theorem ham_rc_eq_sum_mismatch (w : Word) :
    ham w (rc w) = ∑ i : Fin 10, mismatch w i := by
  unfold ham mismatch
  rw [Finset.card_filter]

theorem mismatch_rev (w : Word) (i : Fin 10) :
    mismatch w (Fin.rev i) = mismatch w i := by
  unfold mismatch rc
  simp only [Fin.rev_rev]
  by_cases h : w i ≠ comp (w (Fin.rev i))
  · have h' : w (Fin.rev i) ≠ comp (w i) := by
      intro hcon
      apply h
      rw [← comp_comp (w i), hcon]
    rw [if_pos h', if_pos h]
  · have h' : ¬ w (Fin.rev i) ≠ comp (w i) := by
      intro hcon
      apply h
      intro heq
      apply hcon
      rw [← comp_comp (w (Fin.rev i)), ← heq]
    rw [if_neg h', if_neg h]

/-- Self reverse-complement distance in length ten is even: the
ten coordinates form five reverse pairs with equal mismatch
indicators. -/
theorem ham_rc_even (w : Word) : ∃ k : ℕ, ham w (rc w) = 2 * k := by
  have hexp : ∑ i : Fin 10, mismatch w i =
      mismatch w 0 + mismatch w 1 + mismatch w 2 + mismatch w 3 +
        mismatch w 4 + mismatch w 5 + mismatch w 6 + mismatch w 7 +
        mismatch w 8 + mismatch w 9 := by
    rw [Finset.sum_fin_eq_sum_range]
    norm_num [Finset.sum_range_succ]
    rfl
  rw [ham_rc_eq_sum_mismatch, hexp]
  have h9 : mismatch w 9 = mismatch w 0 := by
    have := mismatch_rev w 0
    simpa using this
  have h8 : mismatch w 8 = mismatch w 1 := by
    have := mismatch_rev w 1
    simpa using this
  have h7 : mismatch w 7 = mismatch w 2 := by
    have := mismatch_rev w 2
    simpa using this
  have h6 : mismatch w 6 = mismatch w 3 := by
    have := mismatch_rev w 3
    simpa using this
  have h5 : mismatch w 5 = mismatch w 4 := by
    have := mismatch_rev w 4
    simpa using this
  rw [h9, h8, h7, h6, h5]
  exact ⟨mismatch w 0 + mismatch w 1 + mismatch w 2 +
    mismatch w 3 + mismatch w 4, by ring⟩

/-- Hence the self-RC condition `ham ≥ 6` is equivalent to
`ham ∉ {0, 2, 4}`. -/
theorem ham_rc_ge_six_iff_ne (w : Word) :
    6 ≤ ham w (rc w) ↔ ham w (rc w) ≠ 0 ∧ ham w (rc w) ≠ 2 ∧
      ham w (rc w) ≠ 4 := by
  obtain ⟨k, hk⟩ := ham_rc_even w
  constructor
  · intro h; omega
  · intro h; omega

/-- Reverse-complement fixed words exist in length ten; any such
word has self-RC distance zero and is excluded by the self
condition.  The word `AAAAATTTTT` (letters `0,0,0,0,0,3,3,3,3,3`)
is one. -/
theorem exists_rc_fixed : ∃ w : Word, rc w = w := by
  refine ⟨fun i => if i.val < 5 then 0 else 3, ?_⟩
  funext i
  fin_cases i <;> rfl

theorem ham_rc_eq_zero_of_rc_fixed {w : Word} (h : rc w = w) :
    ham w (rc w) = 0 := by
  rw [h]; exact ham_self w

/-- A word and its reverse complement cannot both belong to a
code whose cross reverse-complement distances are at least six:
the cross distance from `rc w` to `rc w` is zero. -/
theorem not_both_mem_of_cross_ge_six {C : Finset Word} {w : Word}
    (hC : ∀ a ∈ C, ∀ b ∈ C, 6 ≤ ham (rc a) b)
    (hw : w ∈ C) : rc w ∉ C := by
  intro hrc
  have h := hC w hw (rc w) hrc
  rw [ham_self] at h
  omega

theorem card_image_rc (C : Finset Word) :
    (C.image rc).card = C.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  have := congrArg rc hab
  rwa [rc_rc, rc_rc] at this

/-- Under the cross condition the code and its reverse-complement
image are disjoint, so their union has twice the size: a
65-word code of the assumed kind would give a 130-word
distance-six GC-content-five code by adjoining reverse
complements. -/
theorem card_union_image_rc_of_cross_ge_six {C : Finset Word}
    (hC : ∀ a ∈ C, ∀ b ∈ C, 6 ≤ ham a (rc b)) :
    (C ∪ C.image rc).card = 2 * C.card := by
  have hdisj : Disjoint C (C.image rc) := by
    rw [Finset.disjoint_left]
    intro w hwC hwI
    simp only [Finset.mem_image] at hwI
    obtain ⟨a, haC, haw⟩ := hwI
    have h := hC w hwC a haC
    rw [← haw, ham_self] at h
    omega
  rw [Finset.card_union_of_disjoint hdisj, card_image_rc]
  ring

/-- Words agreeing on the first five coordinates are at distance
at most five, so distance at least six forces agreement on at
most four of the first five coordinates in particular. -/
theorem ham_le_five_of_agree_five {a b : Word}
    (h : ∀ i : Fin 5, a (Fin.castLT i (by omega)) =
      b (Fin.castLT i (by omega))) :
    ham a b ≤ 5 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ ({5, 6, 7, 8, 9} : Finset (Fin 10)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hne
        push Not at hne
        have hlt : i.val < 5 := by
          have h10 := i.isLt
          rcases lt_or_ge i.val 5 with h | h
          · exact h
          · interval_cases hiv : i.val
            · exact absurd (Fin.ext hiv) hne.1
            · exact absurd (Fin.ext hiv) hne.2.1
            · exact absurd (Fin.ext hiv) hne.2.2.1
            · exact absurd (Fin.ext hiv) hne.2.2.2.1
            · exact absurd (Fin.ext hiv) hne.2.2.2.2
        have hi' : i = Fin.castLT ⟨i.val, hlt⟩ (by omega) := Fin.ext rfl
        exact hi (hi' ▸ h ⟨i.val, hlt⟩)
    _ = 5 := by decide

/-- Puncturing five coordinates: a length-ten distance-six code
has at most `4 ^ 5 = 1024` words. -/
theorem card_le_of_pairwise_ham_ge_six {C : Finset Word}
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 6 ≤ ham a b) :
    C.card ≤ 1024 := by
  calc C.card ≤ (Finset.univ : Finset (Fin 5 → Fin 4)).card := by
        apply Finset.card_le_card_of_injOn
          (fun w i => w (Fin.castLT i (by omega)))
        · intro w _; exact Finset.mem_univ _
        · intro a ha b hb hab
          by_contra hne
          have h6 := hC a ha b hb hne
          have h5 := ham_le_five_of_agree_five (a := a) (b := b)
            (fun i => congrFun hab i)
          omega
    _ = 1024 := by simp [Finset.card_univ]

/-- Radius-two balls around codewords at distance at least six
are disjoint, with room to spare. -/
theorem ball_disjoint {a b : Word} (h : 6 ≤ ham a b) :
    Disjoint (Finset.univ.filter fun w => ham a w ≤ 2)
      (Finset.univ.filter fun w => ham b w ≤ 2) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  have htri := ham_triangle a w b
  rw [ham_comm w b] at htri
  omega

/-- Scale arithmetic: record 64, target 65; radius-two ball size
`1 + 30 + 405 = 436` and sphere packing `436 * 65 ≤ 4 ^ 10`
does not obstruct 65, puncturing allows 1024, the
reverse-complement union would have 130 words, GC-content-5
words number `C(10,5) * 2 ^ 5 * 2 ^ 5 = 258048`, and the
Griesmer sum for a quaternary `[10,4,6]` code is
`6 + 2 + 1 + 1 = 10`. -/
theorem scale_window :
    64 < 65 ∧ 1 + 30 + 405 = 436 ∧ 436 * 65 ≤ 4 ^ 10 ∧
      65 ≤ 1024 ∧ 2 * 65 = 130 ∧
      Nat.choose 10 5 * 2 ^ 5 * 2 ^ 5 = 258048 ∧
      6 + 2 + 1 + 1 = 10 ∧ 4 ^ 4 = 256 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide, by norm_num, by norm_num⟩

theorem main_subcase :
    (∀ a b c : Word, ham a c ≤ ham a b + ham b c) ∧
    (∀ w : Word, gc (rc w) = gc w) ∧
    (∀ w : Word, 6 ≤ ham w (rc w) ↔
      ham w (rc w) ≠ 0 ∧ ham w (rc w) ≠ 2 ∧ ham w (rc w) ≠ 4) ∧
    (∀ C : Finset Word,
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 6 ≤ ham a b) → C.card ≤ 1024) ∧
    (∀ C : Finset Word,
      (∀ a ∈ C, ∀ b ∈ C, 6 ≤ ham a (rc b)) →
      (C ∪ C.image rc).card = 2 * C.card) ∧
    64 < 65 := by
  exact ⟨fun a b c => ham_triangle a b c, gc_rc_eq,
    ham_rc_ge_six_iff_ne,
    fun _ hC => card_le_of_pairwise_ham_ge_six hC,
    fun _ hC => card_union_image_rc_of_cross_ge_six hC,
    scale_window.1⟩

end DnaCode1065Subcases

#print axioms DnaCode1065Subcases.comp_comp
#print axioms DnaCode1065Subcases.comp_ne_self
#print axioms DnaCode1065Subcases.comp_gc_iff
#print axioms DnaCode1065Subcases.rc_rc
#print axioms DnaCode1065Subcases.ham_self
#print axioms DnaCode1065Subcases.ham_comm
#print axioms DnaCode1065Subcases.ham_le_ten
#print axioms DnaCode1065Subcases.ham_eq_zero_iff
#print axioms DnaCode1065Subcases.ham_triangle
#print axioms DnaCode1065Subcases.gc_rc_eq
#print axioms DnaCode1065Subcases.gc_compWord_eq
#print axioms DnaCode1065Subcases.ham_compWord
#print axioms DnaCode1065Subcases.ham_rc_rc
#print axioms DnaCode1065Subcases.gc_eq_sum
#print axioms DnaCode1065Subcases.at_count_of_gc_eq_five
#print axioms DnaCode1065Subcases.mismatch_rev
#print axioms DnaCode1065Subcases.ham_rc_even
#print axioms DnaCode1065Subcases.ham_rc_ge_six_iff_ne
#print axioms DnaCode1065Subcases.exists_rc_fixed
#print axioms DnaCode1065Subcases.ham_rc_eq_zero_of_rc_fixed
#print axioms DnaCode1065Subcases.not_both_mem_of_cross_ge_six
#print axioms DnaCode1065Subcases.card_image_rc
#print axioms DnaCode1065Subcases.card_union_image_rc_of_cross_ge_six
#print axioms DnaCode1065Subcases.ham_le_five_of_agree_five
#print axioms DnaCode1065Subcases.card_le_of_pairwise_ham_ge_six
#print axioms DnaCode1065Subcases.ball_disjoint
#print axioms DnaCode1065Subcases.scale_window
#print axioms DnaCode1065Subcases.main_subcase
