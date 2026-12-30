import Mathlib.Tactic

/-!
# DNA GC/RC code length-seven distance-four subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`dna-code-gc-rc-7-4-3` (more than 36 DNA barcodes of length 7 at
distance 4).  Assumed reading, disclosed and not verified against
the brief (desk `steps_paused`, no lease): GC content exactly 3,
Hamming distance at least 4 pairwise and against every reverse
complement including itself.  Letters are `Fin 4` with `0 = A`,
`1 = C`, `2 = G`, `3 = T`, so GC letters are `1` and `2` and
complementation is `c ↦ 3 - c`.

Elementary subcases only: Hamming basics, reverse-complement
involution and isometry, GC preservation, the odd-length centre
phenomenon (self-RC distance is odd, so `≥ 4` means `≥ 5`),
a two-coordinate puncturing
bound, disjoint radius-one balls, and scale arithmetic.  No
37-word code is exhibited and impossibility is not proved; the
posed problem is untouched.
-/

namespace DnaCode743Subcases

abbrev Word := Fin 7 → Fin 4

def comp (c : Fin 4) : Fin 4 := ⟨3 - c.val, by have := c.isLt; omega⟩

def rc (w : Word) : Word := fun i => comp (w (Fin.rev i))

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

theorem ne_rc_self (w : Word) : w ≠ rc w := by
  intro h
  have h3 := congrFun h 3
  simp [rc] at h3
  exact comp_ne_self (w 3) h3.symm

theorem ham_self (a : Word) : ham a a = 0 := by
  simp [ham]

theorem ham_comm (a b : Word) : ham a b = ham b a := by
  unfold ham
  congr 1
  ext i
  simp [ne_comm]

theorem ham_le_seven (a b : Word) : ham a b ≤ 7 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = 7 := by simp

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

theorem gc_eq_sum (w : Word) : gc w = ∑ i : Fin 7, gcInd (w i) := by
  unfold gc gcInd
  rw [Finset.card_filter]

/-- GC content three in length seven leaves exactly four
AT letters. -/
theorem at_count_of_gc_eq_three {w : Word} (h : gc w = 3) :
    (Finset.univ.filter fun i => ¬ (w i = 1 ∨ w i = 2)).card = 4 := by
  have hsum : (Finset.univ.filter fun i => w i = 1 ∨ w i = 2).card +
      (Finset.univ.filter fun i => ¬ (w i = 1 ∨ w i = 2)).card = 7 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  unfold gc at h
  omega

def mismatch (w : Word) (i : Fin 7) : ℕ :=
  if w i ≠ rc w i then 1 else 0

theorem ham_rc_eq_sum_mismatch (w : Word) :
    ham w (rc w) = ∑ i : Fin 7, mismatch w i := by
  unfold ham mismatch
  rw [Finset.card_filter]

theorem mismatch_rev (w : Word) (i : Fin 7) :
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

theorem mismatch_centre (w : Word) : mismatch w 3 = 1 := by
  unfold mismatch
  rw [if_pos]
  exact fun h => comp_ne_self (w 3) h.symm

/-- Self reverse-complement distance in length seven is odd. -/
theorem ham_rc_odd (w : Word) : ∃ k : ℕ, ham w (rc w) = 2 * k + 1 := by
  rw [ham_rc_eq_sum_mismatch, Fin.sum_univ_seven]
  have h6 : mismatch w 6 = mismatch w 0 := by
    have := mismatch_rev w 0
    simpa using this
  have h5 : mismatch w 5 = mismatch w 1 := by
    have := mismatch_rev w 1
    simpa using this
  have h4 : mismatch w 4 = mismatch w 2 := by
    have := mismatch_rev w 2
    simpa using this
  rw [h6, h5, h4, mismatch_centre]
  exact ⟨mismatch w 0 + mismatch w 1 + mismatch w 2, by ring⟩

/-- Hence the self-RC condition `ham ≥ 4` is equivalent to
`ham ≥ 5`, and to `ham ∉ {1, 3}`. -/
theorem ham_rc_ge_four_iff_ge_five (w : Word) :
    4 ≤ ham w (rc w) ↔ 5 ≤ ham w (rc w) := by
  obtain ⟨k, hk⟩ := ham_rc_odd w
  omega

theorem ham_rc_ge_four_iff_ne (w : Word) :
    4 ≤ ham w (rc w) ↔ ham w (rc w) ≠ 1 ∧ ham w (rc w) ≠ 3 := by
  obtain ⟨k, hk⟩ := ham_rc_odd w
  constructor
  · intro h; omega
  · intro h; omega

/-- Words agreeing on the first five coordinates are at distance
at most two. -/
theorem ham_le_two_of_agree_five {a b : Word}
    (h : ∀ i : Fin 5, a (Fin.castLT i (by omega)) =
      b (Fin.castLT i (by omega))) :
    ham a b ≤ 2 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ ({5, 6} : Finset (Fin 7)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hne
        push Not at hne
        have hlt : i.val < 5 := by
          have h7 := i.isLt
          rcases lt_or_ge i.val 5 with h | h
          · exact h
          · interval_cases hiv : i.val
            · exact absurd (Fin.ext hiv) hne.1
            · exact absurd (Fin.ext hiv) hne.2
        have hi' : i = Fin.castLT ⟨i.val, hlt⟩ (by omega) := Fin.ext rfl
        exact hi (hi' ▸ h ⟨i.val, hlt⟩)
    _ = 2 := by decide

/-- Puncturing two coordinates: a length-seven distance-four
code has at most `4 ^ 5 = 1024` words. -/
theorem card_le_of_pairwise_ham_ge_four {C : Finset Word}
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 4 ≤ ham a b) :
    C.card ≤ 1024 := by
  calc C.card ≤ (Finset.univ : Finset (Fin 5 → Fin 4)).card := by
        apply Finset.card_le_card_of_injOn
          (fun w i => w (Fin.castLT i (by omega)))
        · intro w _; exact Finset.mem_univ _
        · intro a ha b hb hab
          by_contra hne
          have h4 := hC a ha b hb hne
          have h2 := ham_le_two_of_agree_five (a := a) (b := b)
            (fun i => congrFun hab i)
          omega
    _ = 1024 := by simp [Finset.card_univ]

/-- Radius-one balls around codewords at distance at least four
are disjoint, with room to spare. -/
theorem ball_disjoint {a b : Word} (h : 4 ≤ ham a b) :
    Disjoint (Finset.univ.filter fun w => ham a w ≤ 1)
      (Finset.univ.filter fun w => ham b w ≤ 1) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  have htri := ham_triangle a w b
  rw [ham_comm w b] at htri
  omega

theorem card_image_rc (C : Finset Word) :
    (C.image rc).card = C.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  have := congrArg rc hab
  rwa [rc_rc, rc_rc] at this

/-- Scale arithmetic: record 36, target 37; sphere packing
`22 * 37 ≤ 4 ^ 7` does not obstruct 37, puncturing allows
1024, and GC-content-3 words number
`C(7,3) * 2 ^ 3 * 2 ^ 4 = 4480`. -/
theorem scale_window :
    36 < 37 ∧ 22 * 37 ≤ 4 ^ 7 ∧ 37 ≤ 1024 ∧
      Nat.choose 7 3 * 2 ^ 3 * 2 ^ 4 = 4480 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

theorem main_subcase :
    (∀ a b c : Word, ham a c ≤ ham a b + ham b c) ∧
    (∀ w : Word, gc (rc w) = gc w) ∧
    (∀ w : Word, 4 ≤ ham w (rc w) ↔ 5 ≤ ham w (rc w)) ∧
    (∀ C : Finset Word,
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 4 ≤ ham a b) → C.card ≤ 1024) ∧
    36 < 37 := by
  exact ⟨fun a b c => ham_triangle a b c, gc_rc_eq,
    ham_rc_ge_four_iff_ge_five,
    fun _ hC => card_le_of_pairwise_ham_ge_four hC,
    scale_window.1⟩

end DnaCode743Subcases

#print axioms DnaCode743Subcases.comp_comp
#print axioms DnaCode743Subcases.comp_ne_self
#print axioms DnaCode743Subcases.comp_gc_iff
#print axioms DnaCode743Subcases.rc_rc
#print axioms DnaCode743Subcases.ne_rc_self
#print axioms DnaCode743Subcases.ham_self
#print axioms DnaCode743Subcases.ham_comm
#print axioms DnaCode743Subcases.ham_le_seven
#print axioms DnaCode743Subcases.ham_eq_zero_iff
#print axioms DnaCode743Subcases.ham_triangle
#print axioms DnaCode743Subcases.gc_rc_eq
#print axioms DnaCode743Subcases.ham_rc_rc
#print axioms DnaCode743Subcases.gc_eq_sum
#print axioms DnaCode743Subcases.at_count_of_gc_eq_three
#print axioms DnaCode743Subcases.mismatch_rev
#print axioms DnaCode743Subcases.mismatch_centre
#print axioms DnaCode743Subcases.ham_rc_odd
#print axioms DnaCode743Subcases.ham_rc_ge_four_iff_ge_five
#print axioms DnaCode743Subcases.ham_rc_ge_four_iff_ne
#print axioms DnaCode743Subcases.ham_le_two_of_agree_five
#print axioms DnaCode743Subcases.card_le_of_pairwise_ham_ge_four
#print axioms DnaCode743Subcases.ball_disjoint
#print axioms DnaCode743Subcases.card_image_rc
#print axioms DnaCode743Subcases.scale_window
#print axioms DnaCode743Subcases.main_subcase
