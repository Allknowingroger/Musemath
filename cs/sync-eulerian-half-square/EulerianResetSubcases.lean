import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# sync-eulerian-half-square — non-progress subcases (entry 545)

Own explicit definitions.  Whether every synchronizing
Eulerian automaton on `n` states has a reset word of length
at most `(n^2 - 3) / 2` is untouched; no reset-word upper
bound and no lower-bound family is proved here.  Catalogue
known: `n^2 - n log2 n + O(n)` proved, and a 4-letter family
reaches `floor ((n^2 - 3) / 2)`.

Proved, for a deterministic automaton `δ : V → A → V` with
runs over words, reset words (all states end together), and
the Eulerian condition that every state has indegree equal
to the alphabet size (its outdegree): runs compose over
concatenation; a reset word stays reset under extension;
the empty word resets only a subsingleton; a word all of
whose letters act injectively never merges two states, so
an automaton of permutation letters on at least two states
has no reset word; a shortest reset word ends in a
non-injective letter; indegrees sum to `n * |A|`; a letter
whose fibres have size at most `k` has image at least
`n / k` in the form `n ≤ k * |image|`; every state of an
Eulerian automaton over a nonempty alphabet has a
predecessor; some state has indegree at least `|A|` and
some at most `|A|`; and the bound arithmetic
`2 * ((n^2 - 3) / 2) ≤ n^2 - 3` and `(n^2 - 3) / 2 < n^2 - n`
for `n ≥ 3`.
-/

namespace EulerianResetSubcases

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable (δ : V → A → V)

/-- Run of a word from a state. -/
def run : V → List A → V
  | x, [] => x
  | x, a :: w => run (δ x a) w

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem run_nil (x : V) : run δ x [] = x := rfl

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem run_cons (x : V) (a : A) (w : List A) :
    run δ x (a :: w) = run δ (δ x a) w := rfl

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem run_append (x : V) (w u : List A) :
    run δ x (w ++ u) = run δ (run δ x w) u := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (x := δ x a)

/-- A word resets the automaton if all states end together. -/
def Resets (w : List A) : Prop := ∀ x y : V, run δ x w = run δ y w

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem resets_append (w u : List A) (h : Resets δ w) :
    Resets δ (w ++ u) := by
  intro x y
  rw [run_append, run_append, h x y]

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem resets_nil_iff : Resets δ [] ↔ ∀ x y : V, x = y := Iff.rfl

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem not_resets_nil (x y : V) (h : x ≠ y) : ¬ Resets δ [] :=
  fun hr => h (hr x y)

omit [Fintype V] [DecidableEq V] [Fintype A] in
/-- If every letter of a word acts injectively, the run is
injective in the starting state. -/
theorem run_injective_of_forall_injective (w : List A)
    (h : ∀ a ∈ w, Function.Injective (fun x => δ x a)) :
    Function.Injective (fun x => run δ x w) := by
  induction w with
  | nil => exact fun x y hxy => hxy
  | cons a w ih =>
    intro x y hxy
    have h1 : run δ (δ x a) w = run δ (δ y a) w := hxy
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb)) h1
    exact h a List.mem_cons_self h2

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem not_resets_of_forall_injective (w : List A) (x y : V)
    (hxy : x ≠ y)
    (h : ∀ a ∈ w, Function.Injective (fun x => δ x a)) :
    ¬ Resets δ w :=
  fun hr => hxy (run_injective_of_forall_injective δ w h (hr x y))

omit [Fintype V] [DecidableEq V] [Fintype A] in
/-- A shortest reset word (no shorter reset word) of positive
length ends in a letter that is not injective: the prefix
before the last letter does not reset, so two states are
still apart there and the last letter merges them.  Stated
for a reset word `w ++ [a]` whose prefix `w` does not reset. -/
theorem last_letter_not_injective (w : List A) (a : A)
    (hreset : Resets δ (w ++ [a])) (hpre : ¬ Resets δ w) :
    ¬ Function.Injective (fun x => δ x a) := by
  intro hinj
  apply hpre
  intro x y
  have h := hreset x y
  rw [run_append, run_append] at h
  have h1 : run δ (run δ x w) [a] = δ (run δ x w) a := rfl
  have h2 : run δ (run δ y w) [a] = δ (run δ y w) a := rfl
  rw [h1, h2] at h
  exact hinj h

/-- Indegree of a state: number of (state, letter) pairs
mapping to it. -/
def indeg (v : V) : ℕ :=
  (Finset.univ.filter (fun p : V × A => δ p.1 p.2 = v)).card

/-- Eulerian: indegree equals outdegree `|A|` everywhere. -/
def Eulerian : Prop := ∀ v : V, indeg δ v = Fintype.card A

theorem sum_indeg : ∑ v : V, indeg δ v
    = Fintype.card V * Fintype.card A := by
  have h : ∑ v : V, indeg δ v
      = (Finset.univ : Finset (V × A)).card := by
    unfold indeg
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : V × A => δ p.1 p.2)
      (s := Finset.univ) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)]
  rw [h, Finset.card_univ, Fintype.card_prod]

theorem exists_indeg_ge [Nonempty V] : ∃ v : V, Fintype.card A ≤ indeg δ v := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hsum := sum_indeg δ
  have hlt : ∑ v : V, indeg δ v
      < ∑ _v : V, Fintype.card A := by
    apply Finset.sum_lt_sum
    · intro v _; exact le_of_lt (h v)
    · exact ⟨Classical.arbitrary V, Finset.mem_univ _, h _⟩
  simp at hlt
  omega

theorem exists_indeg_le [Nonempty V] :
    ∃ v : V, indeg δ v ≤ Fintype.card A := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hsum := sum_indeg δ
  have hlt : ∑ _v : V, Fintype.card A
      < ∑ v : V, indeg δ v :=
    Finset.sum_lt_sum (fun v _ => le_of_lt (h v))
      ⟨Classical.arbitrary V, Finset.mem_univ _, h _⟩
  simp at hlt
  omega

/-- Every state of an Eulerian automaton over a nonempty
alphabet has a predecessor. -/
theorem exists_pred_of_eulerian (hE : Eulerian δ) [Nonempty A]
    (v : V) : ∃ x : V, ∃ a : A, δ x a = v := by
  have hpos : 0 < indeg δ v := by
    rw [hE v]; exact Fintype.card_pos
  unfold indeg at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  exact ⟨p.1, p.2, hp.2⟩

omit [Fintype A] in
/-- A letter with fibres of size at most `k` has large image:
`n ≤ k * |image|`. -/
theorem card_le_mul_card_image (a : A) (k : ℕ)
    (hk : ∀ v : V,
      (Finset.univ.filter (fun x : V => δ x a = v)).card ≤ k) :
    Fintype.card V ≤ k * (Finset.univ.image (fun x => δ x a)).card := by
  have h := Finset.card_le_mul_card_image_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image (fun x => δ x a))
    (f := fun x => δ x a) (n := k)
    (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    (fun v _ => hk v)
  simpa using h

theorem bound_arith (n : ℕ) (hn : 3 ≤ n) :
    2 * ((n ^ 2 - 3) / 2) ≤ n ^ 2 - 3 ∧ (n ^ 2 - 3) / 2 < n ^ 2 - n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hexp : (3 + m) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
  rw [hexp]
  constructor
  · exact Nat.mul_div_le _ _
  · have h1 : m ^ 2 + 6 * m + 9 - 3
        < 2 * (m ^ 2 + 6 * m + 9 - (3 + m)) := by
      have : 0 ≤ m ^ 2 := Nat.zero_le _
      omega
    omega

theorem main_subcase [Nonempty A] (hE : Eulerian δ) (v : V) :
    (∃ x : V, ∃ a : A, δ x a = v) ∧ indeg δ v = Fintype.card A :=
  ⟨exists_pred_of_eulerian δ hE v, hE v⟩

#print axioms run_append
#print axioms resets_append
#print axioms resets_nil_iff
#print axioms not_resets_nil
#print axioms run_injective_of_forall_injective
#print axioms not_resets_of_forall_injective
#print axioms last_letter_not_injective
#print axioms sum_indeg
#print axioms exists_indeg_ge
#print axioms exists_indeg_le
#print axioms exists_pred_of_eulerian
#print axioms card_le_mul_card_image
#print axioms bound_arith
#print axioms main_subcase

end EulerianResetSubcases
