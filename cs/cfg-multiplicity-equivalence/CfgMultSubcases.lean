import Mathlib.Tactic

/-!
# CFG multiplicity equivalence — subcases

Own explicit definitions.  Explicitly non-progress: decidability of
whether two context-free grammars give every word the same number of
derivations is untouched.  We model a grammar abstractly by its
derivation-count function `count : List α → ℕ`, its language as the
support of `count`, multiplicity equivalence as equality of count
functions, and unambiguity as `count w ≤ 1` for all `w`.  Proved:
multiplicity equivalence is an equivalence relation, implies equal
languages, and for two unambiguous grammars is equivalent to equal
languages; unambiguity transfers across multiplicity equivalence;
agreement on a finite list of words is decidable.  Examples over
`{a}`: the Catalan-count grammar (modelled on `S → SS | a`) and the
count-one grammar (modelled on `S → aS | a`) have the same language
`a⁺` but are not multiplicity equivalent (`aaa` has counts 2 and 1),
and only the second is unambiguous.
-/

namespace CfgMult

/-- A grammar modelled by its derivation-count function. -/
structure MultGrammar (α : Type) where
  count : List α → ℕ

/-- The language: words with at least one derivation. -/
def lang {α : Type} (g : MultGrammar α) : Set (List α) :=
  {w | 0 < g.count w}

/-- Multiplicity equivalence: same derivation count for every word. -/
def Equiv {α : Type} (g h : MultGrammar α) : Prop :=
  ∀ w, g.count w = h.count w

/-- Unambiguous: every word has at most one derivation. -/
def Unambiguous {α : Type} (g : MultGrammar α) : Prop :=
  ∀ w, g.count w ≤ 1

theorem equiv_refl {α : Type} (g : MultGrammar α) : Equiv g g :=
  fun _ => rfl

theorem equiv_symm {α : Type} {g h : MultGrammar α} (hgh : Equiv g h) :
    Equiv h g :=
  fun w => (hgh w).symm

theorem equiv_trans {α : Type} {g h k : MultGrammar α}
    (hgh : Equiv g h) (hhk : Equiv h k) : Equiv g k :=
  fun w => (hgh w).trans (hhk w)

theorem lang_eq_of_equiv {α : Type} {g h : MultGrammar α}
    (hgh : Equiv g h) : lang g = lang h := by
  ext w
  simp only [lang, Set.mem_ofPred_eq, hgh w]

theorem equiv_of_unambiguous_lang_eq {α : Type} {g h : MultGrammar α}
    (hg : Unambiguous g) (hh : Unambiguous h) (hl : lang g = lang h) :
    Equiv g h := by
  intro w
  have hmem : (0 < g.count w) ↔ (0 < h.count w) := by
    have h2 : w ∈ lang g ↔ w ∈ lang h := by rw [hl]
    simpa [lang] using h2
  have h1 := hg w
  have h2 := hh w
  omega

theorem unambiguous_of_equiv {α : Type} {g h : MultGrammar α}
    (hgh : Equiv g h) (hg : Unambiguous g) : Unambiguous h :=
  fun w => hgh w ▸ hg w

/-- Agreement of counts on a finite list of words is decidable. -/
instance decidable_forall_mem {α : Type} [DecidableEq α]
    (g h : MultGrammar α) (ws : List (List α)) :
    Decidable (∀ w ∈ ws, g.count w = h.count w) :=
  List.decidableBAll _ _

theorem equiv_of_forall_mem_of_subset {α : Type} {g h : MultGrammar α}
    {ws : List (List α)} (hsub : ∀ w, w ∈ ws)
    (hagree : ∀ w ∈ ws, g.count w = h.count w) : Equiv g h :=
  fun w => hagree w (hsub w)

/-- Catalan numbers built as a list to keep recursion structural. -/
def catalanList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => catalanList n ++
      [∑ i ∈ Finset.range (n + 1),
        (catalanList n).getD i 0 * (catalanList n).getD (n - i) 0]

/-- The `n`-th Catalan number. -/
def catalanRec (n : ℕ) : ℕ := (catalanList n).getD n 0

theorem catalanList_length : ∀ n, (catalanList n).length = n + 1
  | 0 => rfl
  | n + 1 => by
      simp [catalanList, catalanList_length n]

theorem getD_pos_of_forall {l : List ℕ} (hl : ∀ x ∈ l, 0 < x)
    {i : ℕ} (hi : i < l.length) : 0 < l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hl _ (List.getElem_mem hi)

theorem catalanList_pos : ∀ n, ∀ x ∈ catalanList n, 0 < x
  | 0 => by simp [catalanList]
  | n + 1 => by
      intro x hx
      simp only [catalanList, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact catalanList_pos n x hx
      · apply Finset.sum_pos
        · intro i hi
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          have hlen := catalanList_length n
          apply Nat.mul_pos
          · exact getD_pos_of_forall (catalanList_pos n) (by omega)
          · exact getD_pos_of_forall (catalanList_pos n) (by omega)
        · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

theorem catalanRec_values :
    catalanRec 0 = 1 ∧ catalanRec 1 = 1 ∧ catalanRec 2 = 2 ∧
    catalanRec 3 = 5 ∧ catalanRec 4 = 14 := by
  decide

theorem catalanRec_pos (n : ℕ) : 0 < catalanRec n :=
  getD_pos_of_forall (catalanList_pos n) (by
    rw [catalanList_length]; omega)

/-- Words over `{a}`: nonempty and every letter is `a`. -/
def IsAPos (w : List Char) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, c = 'a'

instance : DecidablePred IsAPos := fun w =>
  inferInstanceAs (Decidable (w ≠ [] ∧ ∀ c ∈ w, c = 'a'))

/-- Catalan-count grammar, modelled on `S → SS | a`. -/
def grammarAmb : MultGrammar Char where
  count w := if IsAPos w then catalanRec (w.length - 1) else 0

/-- Count-one grammar, modelled on `S → aS | a`. -/
def grammarUnamb : MultGrammar Char where
  count w := if IsAPos w then 1 else 0

theorem lang_grammarAmb : lang grammarAmb = {w | IsAPos w} := by
  ext w
  simp only [lang, grammarAmb, Set.mem_ofPred_eq]
  by_cases hw : IsAPos w <;> simp [hw, catalanRec_pos]

theorem lang_grammarUnamb : lang grammarUnamb = {w | IsAPos w} := by
  ext w
  simp only [lang, grammarUnamb, Set.mem_ofPred_eq]
  by_cases hw : IsAPos w <;> simp [hw]

theorem same_lang_examples : lang grammarAmb = lang grammarUnamb := by
  rw [lang_grammarAmb, lang_grammarUnamb]

theorem not_equiv_examples : ¬ Equiv grammarAmb grammarUnamb := by
  intro h
  have h3 := h ['a', 'a', 'a']
  simp [grammarAmb, grammarUnamb, IsAPos, catalanRec_values] at h3

theorem unambiguous_grammarUnamb : Unambiguous grammarUnamb := by
  intro w
  simp only [grammarUnamb]
  by_cases hw : IsAPos w <;> simp [hw]

theorem not_unambiguous_grammarAmb : ¬ Unambiguous grammarAmb := by
  intro h
  have h3 := h ['a', 'a', 'a']
  simp [grammarAmb, IsAPos, catalanRec_values] at h3

theorem main_subcase :
    (∀ {α : Type} {g h : MultGrammar α}, Equiv g h → lang g = lang h) ∧
    lang grammarAmb = lang grammarUnamb ∧
    ¬ Equiv grammarAmb grammarUnamb ∧
    Unambiguous grammarUnamb ∧ ¬ Unambiguous grammarAmb :=
  ⟨fun hgh => lang_eq_of_equiv hgh, same_lang_examples,
   not_equiv_examples, unambiguous_grammarUnamb,
   not_unambiguous_grammarAmb⟩

#print axioms equiv_refl
#print axioms equiv_symm
#print axioms equiv_trans
#print axioms lang_eq_of_equiv
#print axioms equiv_of_unambiguous_lang_eq
#print axioms unambiguous_of_equiv
#print axioms catalanRec_values
#print axioms catalanRec_pos
#print axioms same_lang_examples
#print axioms not_equiv_examples
#print axioms unambiguous_grammarUnamb
#print axioms not_unambiguous_grammarAmb
#print axioms main_subcase

end CfgMult
