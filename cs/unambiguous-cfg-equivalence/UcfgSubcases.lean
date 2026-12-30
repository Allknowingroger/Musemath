import Mathlib.Tactic

/-!
# Unambiguous CFG equivalence — subcases

Own explicit definitions. Explicitly non-progress: decidability of
equivalence of unambiguous context-free grammars is untouched. A grammar
is modelled by its derivation-count function; unambiguous means every
word has at most one derivation; language equivalence means equal
supports. Proved: language equivalence is an equivalence relation;
unambiguity is determined by the count function and transfers across
count equality; two unambiguous grammars with the same language have
identical counts (so under the promise, language equivalence and count
equivalence coincide); agreement on a finite list is decidable; bounded
agreement does not imply equivalence (for every `k`, two unambiguous
grammars over a one-letter alphabet agree on all words of length `≤ k`
but have different languages); without the promise on both sides, equal
languages do not imply equal counts.
-/

namespace Ucfg

structure Grammar (α : Type) where
  count : List α → ℕ

def lang {α : Type} (g : Grammar α) : Set (List α) := {w | 0 < g.count w}

def Unamb {α : Type} (g : Grammar α) : Prop := ∀ w, g.count w ≤ 1

def LangEquiv {α : Type} (g h : Grammar α) : Prop := lang g = lang h

def CountEquiv {α : Type} (g h : Grammar α) : Prop :=
  ∀ w, g.count w = h.count w

theorem langEquiv_refl {α : Type} (g : Grammar α) : LangEquiv g g := rfl

theorem langEquiv_symm {α : Type} {g h : Grammar α}
    (hgh : LangEquiv g h) : LangEquiv h g := hgh.symm

theorem langEquiv_trans {α : Type} {g h k : Grammar α}
    (hgh : LangEquiv g h) (hhk : LangEquiv h k) : LangEquiv g k :=
  hgh.trans hhk

theorem countEquiv_langEquiv {α : Type} {g h : Grammar α}
    (hgh : CountEquiv g h) : LangEquiv g h := by
  ext w
  simp only [lang, Set.mem_ofPred_eq, hgh w]

theorem unamb_of_countEquiv {α : Type} {g h : Grammar α}
    (hgh : CountEquiv g h) (hg : Unamb g) : Unamb h :=
  fun w => hgh w ▸ hg w

/-- Under the unambiguity promise on both sides, language equivalence
and count equivalence coincide. -/
theorem countEquiv_iff_langEquiv_of_unamb {α : Type} {g h : Grammar α}
    (hg : Unamb g) (hh : Unamb h) :
    CountEquiv g h ↔ LangEquiv g h := by
  constructor
  · exact countEquiv_langEquiv
  · intro hl w
    have hmem : (0 < g.count w) ↔ (0 < h.count w) := by
      have h2 : w ∈ lang g ↔ w ∈ lang h := by rw [hl]
      simpa [lang] using h2
    have h1 := hg w
    have h2 := hh w
    omega

/-- Agreement of languages on a finite list of words is decidable. -/
instance decidable_agree_mem {α : Type} [DecidableEq α]
    (g h : Grammar α) (ws : List (List α)) :
    Decidable (∀ w ∈ ws, (0 < g.count w) ↔ (0 < h.count w)) :=
  List.decidableBAll _ _

theorem langEquiv_of_agree_of_subset {α : Type} {g h : Grammar α}
    {ws : List (List α)} (hsub : ∀ w, w ∈ ws)
    (hagree : ∀ w ∈ ws, (0 < g.count w) ↔ (0 < h.count w)) :
    LangEquiv g h := by
  ext w
  exact hagree w (hsub w)

/-- Inclusion both ways gives equivalence. -/
theorem langEquiv_of_subset_subset {α : Type} {g h : Grammar α}
    (h1 : lang g ⊆ lang h) (h2 : lang h ⊆ lang g) : LangEquiv g h :=
  Set.Subset.antisymm h1 h2

/-- The grammar generating every word exactly once (one-letter alphabet
model). -/
def allOnce : Grammar Unit where
  count _ := 1

/-- The grammar generating words of length at most `k`, once each. -/
def uptoOnce (k : ℕ) : Grammar Unit where
  count w := if w.length ≤ k then 1 else 0

theorem unamb_allOnce : Unamb allOnce := fun _ => le_rfl

theorem unamb_uptoOnce (k : ℕ) : Unamb (uptoOnce k) := by
  intro w
  show (if w.length ≤ k then 1 else 0) ≤ 1
  split <;> simp

/-- Bounded agreement does not imply equivalence: for every `k` the two
unambiguous grammars above agree on all words of length `≤ k` yet are
not language equivalent. -/
theorem bounded_agree_not_equiv (k : ℕ) :
    (∀ w : List Unit, w.length ≤ k →
      ((0 < allOnce.count w) ↔ (0 < (uptoOnce k).count w))) ∧
    ¬ LangEquiv allOnce (uptoOnce k) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    show (0 < 1) ↔ (0 < (if w.length ≤ k then 1 else 0))
    rw [if_pos hw]
  · intro hl
    have hmem : (List.replicate (k + 1) ()) ∈ lang allOnce ↔
        (List.replicate (k + 1) ()) ∈ lang (uptoOnce k) := by rw [hl]
    simp [lang, allOnce, uptoOnce] at hmem

/-- A grammar with count equal to word length: same language as the
count-one-on-nonempty grammar, but ambiguous. -/
def lenCount : Grammar Unit where
  count w := w.length

def nonemptyOnce : Grammar Unit where
  count w := if w = [] then 0 else 1

theorem unamb_nonemptyOnce : Unamb nonemptyOnce := by
  intro w
  show (if w = [] then 0 else 1) ≤ 1
  split <;> simp

theorem not_unamb_lenCount : ¬ Unamb lenCount := by
  intro h
  have := h [(), ()]
  simp [lenCount] at this

/-- Without the promise on both sides, equal languages do not imply
equal counts. -/
theorem langEquiv_not_countEquiv :
    LangEquiv lenCount nonemptyOnce ∧
    ¬ CountEquiv lenCount nonemptyOnce := by
  constructor
  · ext w
    simp only [lang, Set.mem_ofPred_eq, lenCount, nonemptyOnce]
    by_cases hw : w = []
    · simp [hw]
    · have hlen : 0 < w.length := List.length_pos_iff_ne_nil.mpr hw
      simp [hw, hlen]
  · intro h
    have := h [(), ()]
    simp [lenCount, nonemptyOnce] at this

theorem main_subcase :
    (∀ (g : Grammar Unit), LangEquiv g g) ∧
    (∀ k : ℕ, ¬ LangEquiv allOnce (uptoOnce k)) ∧
    LangEquiv lenCount nonemptyOnce ∧
    ¬ CountEquiv lenCount nonemptyOnce :=
  ⟨langEquiv_refl, fun k => (bounded_agree_not_equiv k).2,
   langEquiv_not_countEquiv.1, langEquiv_not_countEquiv.2⟩

#print axioms langEquiv_refl
#print axioms countEquiv_langEquiv
#print axioms countEquiv_iff_langEquiv_of_unamb
#print axioms langEquiv_of_subset_subset
#print axioms unamb_allOnce
#print axioms unamb_uptoOnce
#print axioms bounded_agree_not_equiv
#print axioms langEquiv_not_countEquiv
#print axioms main_subcase

end Ucfg
