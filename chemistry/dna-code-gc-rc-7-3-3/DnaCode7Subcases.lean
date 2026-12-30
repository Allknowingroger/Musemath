import Mathlib.Tactic

/-!
# DNA GC/RC code length-seven subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`dna-code-gc-rc-7-3-3` (more than 138 DNA barcodes of length 7 at
distance 3).  Assumed reading, disclosed and not verified against
the brief (desk outage, no lease): GC content exactly 3, Hamming
distance at least 3 pairwise and against every reverse complement
including itself.  Letters are `Fin 4` with `0 = A`, `1 = C`,
`2 = G`, `3 = T`, so GC letters are `1` and `2` and
complementation is `c ↦ 3 - c`.

These are elementary subcases only: Hamming basics, the
reverse-complement involution, GC preservation, the odd-length
centre phenomenon (self-RC distance is always odd), a puncturing
bound, disjoint radius-one balls, and scale arithmetic.  They do
not exhibit a 139-word code or prove impossibility; the posed
problem is untouched.
-/

namespace DnaCode7Subcases

/-- A DNA word of length seven. -/
abbrev Word := Fin 7 → Fin 4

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

theorem comp_ne_self (c : Fin 4) : comp c ≠ c := by
  fin_cases c <;> decide

theorem comp_gc_iff (c : Fin 4) :
    (comp c = 1 ∨ comp c = 2) ↔ (c = 1 ∨ c = 2) := by
  fin_cases c <;> decide

theorem rc_rc (w : Word) : rc (rc w) = w := by
  funext i
  simp [rc, Fin.rev_rev, comp_comp]

/-- No word equals its reverse complement in odd length: the centre
letter would have to equal its own complement. -/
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

/-- GC content is preserved by reverse complementation. -/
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

/-- Mismatch indicator against the reverse complement. -/
def mismatch (w : Word) (i : Fin 7) : ℕ :=
  if w i ≠ rc w i then 1 else 0

theorem ham_rc_eq_sum_mismatch (w : Word) :
    ham w (rc w) = ∑ i : Fin 7, mismatch w i := by
  unfold ham mismatch
  rw [Finset.card_filter]

/-- Mismatches come in mirror pairs. -/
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

/-- Self reverse-complement distance in length seven is always
odd: the centre always mismatches and the other six positions
mismatch in mirror pairs. -/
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

/-- Hence the self-RC condition `ham ≥ 3` is equivalent to
`ham ≠ 1`: odd positive distances jump from 1 to at least 3. -/
theorem ham_rc_ge_three_iff_ne_one (w : Word) :
    3 ≤ ham w (rc w) ↔ ham w (rc w) ≠ 1 := by
  obtain ⟨k, hk⟩ := ham_rc_odd w
  constructor
  · intro h h1; omega
  · intro h; omega

/-- Words agreeing on the first six coordinates are at distance
at most one. -/
theorem ham_le_one_of_agree_six {a b : Word}
    (h : ∀ i : Fin 6, a (Fin.castSucc i) = b (Fin.castSucc i)) :
    ham a b ≤ 1 := by
  unfold ham
  calc (Finset.univ.filter fun i => a i ≠ b i).card
      ≤ ({6} : Finset (Fin 7)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_singleton]
        by_contra hne
        have hlt : i.val < 6 := by
          have h7 := i.isLt
          rcases lt_or_ge i.val 6 with h | h
          · exact h
          · interval_cases hiv : i.val
            exact absurd (Fin.ext hiv) hne
        have hi' : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        exact hi (hi' ▸ h ⟨i.val, hlt⟩)
    _ = 1 := Finset.card_singleton 6

/-- Puncturing bound: a length-seven distance-three code has at
most `4 ^ 6 = 4096` words. -/
theorem card_le_of_pairwise_ham_ge_three {C : Finset Word}
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ ham a b) :
    C.card ≤ 4096 := by
  calc C.card ≤ (Finset.univ : Finset (Fin 6 → Fin 4)).card := by
        apply Finset.card_le_card_of_injOn
          (fun w i => w (Fin.castSucc i))
        · intro w _; exact Finset.mem_univ _
        · intro a ha b hb hab
          by_contra hne
          have h3 := hC a ha b hb hne
          have h1 := ham_le_one_of_agree_six (a := a) (b := b)
            (fun i => congrFun hab i)
          omega
    _ = 4096 := by simp [Finset.card_univ]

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

/-- Reverse complementation preserves code size as an image, and
has no fixed word at all in length seven. -/
theorem card_image_rc (C : Finset Word) :
    (C.image rc).card = C.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  have := congrArg rc hab
  rwa [rc_rc, rc_rc] at this

/-- Scale arithmetic: record 138, target 139; sphere packing
`22 * 139 ≤ 4 ^ 7` does not obstruct 139, puncturing allows
4096, and GC-content-3 words number
`C(7,3) * 2 ^ 3 * 2 ^ 4 = 4480`. -/
theorem scale_window :
    138 < 139 ∧ 22 * 139 ≤ 4 ^ 7 ∧ 139 ≤ 4096 ∧
      Nat.choose 7 3 * 2 ^ 3 * 2 ^ 4 = 4480 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

theorem main_subcase :
    (∀ a b c : Word, ham a c ≤ ham a b + ham b c) ∧
    (∀ w : Word, gc (rc w) = gc w) ∧
    (∀ w : Word, ∃ k : ℕ, ham w (rc w) = 2 * k + 1) ∧
    (∀ C : Finset Word,
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ ham a b) → C.card ≤ 4096) ∧
    138 < 139 := by
  exact ⟨fun a b c => ham_triangle a b c, gc_rc_eq, ham_rc_odd,
    fun _ hC => card_le_of_pairwise_ham_ge_three hC,
    scale_window.1⟩

end DnaCode7Subcases

#print axioms DnaCode7Subcases.comp_comp
#print axioms DnaCode7Subcases.comp_ne_self
#print axioms DnaCode7Subcases.comp_gc_iff
#print axioms DnaCode7Subcases.rc_rc
#print axioms DnaCode7Subcases.ne_rc_self
#print axioms DnaCode7Subcases.ham_self
#print axioms DnaCode7Subcases.ham_comm
#print axioms DnaCode7Subcases.ham_le_seven
#print axioms DnaCode7Subcases.ham_eq_zero_iff
#print axioms DnaCode7Subcases.ham_triangle
#print axioms DnaCode7Subcases.gc_rc_eq
#print axioms DnaCode7Subcases.gc_rc_of_gc_eq_three
#print axioms DnaCode7Subcases.ham_rc_rc
#print axioms DnaCode7Subcases.mismatch_rev
#print axioms DnaCode7Subcases.mismatch_centre
#print axioms DnaCode7Subcases.ham_rc_odd
#print axioms DnaCode7Subcases.ham_rc_ge_three_iff_ne_one
#print axioms DnaCode7Subcases.ham_le_one_of_agree_six
#print axioms DnaCode7Subcases.card_le_of_pairwise_ham_ge_three
#print axioms DnaCode7Subcases.ball_disjoint
#print axioms DnaCode7Subcases.card_image_rc
#print axioms DnaCode7Subcases.scale_window
#print axioms DnaCode7Subcases.main_subcase
