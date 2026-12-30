import Mathlib.Tactic

/-!
# deterministic-separability-timed — subcases (explicitly non-progress)

Stated problem (title): can two timed languages be separated by a
deterministic timed automaton?  Own explicit definitions below; not
claimed as a proof of the posed target.  No decision procedure, no
separator construction for general timed languages, and no
undecidability argument is formalised; only elementary shadows:
abstract separator algebra, the overlap obstruction, complement and
monotonicity of separators, the untimed-projection obstruction (a
separator factoring through the untimed word cannot split two timed
words with the same untimed projection), one-clock threshold
separation of finite timestamp sets, complete deterministic
automaton runs and complementation by swapping final states, clock
delay/reset arithmetic, and monotone timestamps.

Genuine attempt (side probe, timed126_search.py, not formalised):
random one-event timestamp samples are essentially never
threshold-separable (20/2000 at n = 5, 0/2000 at n = 10, 20), while
threshold-labelled samples always are, although their untimed words
coincide; gap-labelled two-event samples are always separated by a
gap threshold (1000/1000) and never by an absolute-time threshold
(0/1000); random 6-versus-6 finite languages over words of length
at most 4 are separated by a 1/2/3-state DFA in 0/500, 2/500 and
44/500 trials; 44 two-clock regions (max constant 2) appear on a
0.1 grid.  No decision procedure or general separator construction
found.
-/

namespace TimedSeparabilitySubcases

section SeparatorAlgebra

variable {α : Type*}

/-- `S` separates `L₁` from `L₂`: it contains `L₁` and avoids `L₂`. -/
def Separates (S L₁ L₂ : Set α) : Prop :=
  L₁ ⊆ S ∧ Disjoint S L₂

/-- Separability by some member of a class `C` of candidate separators. -/
def SeparableBy (C : Set (Set α)) (L₁ L₂ : Set α) : Prop :=
  ∃ S ∈ C, Separates S L₁ L₂

/-- Overlap obstruction: a common word allows no separator at all. -/
theorem not_separates_of_mem_inter {L₁ L₂ : Set α} {x : α}
    (h₁ : x ∈ L₁) (h₂ : x ∈ L₂) : ¬ ∃ S, Separates S L₁ L₂ := by
  rintro ⟨S, hsub, hdisj⟩
  exact Set.disjoint_left.mp hdisj (hsub h₁) h₂

/-- Set-theoretically disjoint languages are separated by `L₁` itself;
the whole content of the problem is the restricted separator class. -/
theorem separates_self_of_disjoint {L₁ L₂ : Set α}
    (h : Disjoint L₁ L₂) : Separates L₁ L₁ L₂ :=
  ⟨fun _ hx => hx, h⟩

theorem separableBy_univ_of_disjoint {L₁ L₂ : Set α}
    (h : Disjoint L₁ L₂) : SeparableBy Set.univ L₁ L₂ :=
  ⟨L₁, Set.mem_univ L₁, separates_self_of_disjoint h⟩

/-- Complementing a separator swaps the two languages. -/
theorem separates_compl {S L₁ L₂ : Set α} (h : Separates S L₁ L₂) :
    Separates Sᶜ L₂ L₁ := by
  refine ⟨fun x hx hxS => Set.disjoint_left.mp h.2 hxS hx, ?_⟩
  rw [Set.disjoint_left]
  intro x hxS hx₁
  exact hxS (h.1 hx₁)

/-- Shrinking either language preserves separability. -/
theorem separates_mono {S L₁ L₂ L₁' L₂' : Set α}
    (h : Separates S L₁ L₂) (h₁ : L₁' ⊆ L₁) (h₂ : L₂' ⊆ L₂) :
    Separates S L₁' L₂' :=
  ⟨h₁.trans h.1, h.2.mono_right h₂⟩

/-- Intersection of separators separates intersections from unions. -/
theorem separates_inter {S T L₁ L₂ M₁ M₂ : Set α}
    (hS : Separates S L₁ L₂) (hT : Separates T M₁ M₂) :
    Separates (S ∩ T) (L₁ ∩ M₁) (L₂ ∪ M₂) := by
  refine ⟨Set.inter_subset_inter hS.1 hT.1, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨hxS, hxT⟩ (hx | hx)
  · exact Set.disjoint_left.mp hS.2 hxS hx
  · exact Set.disjoint_left.mp hT.2 hxT hx

/-- Union of separators separates unions from intersections. -/
theorem separates_union {S T L₁ L₂ M₁ M₂ : Set α}
    (hS : Separates S L₁ L₂) (hT : Separates T M₁ M₂) :
    Separates (S ∪ T) (L₁ ∪ M₁) (L₂ ∩ M₂) := by
  refine ⟨Set.union_subset_union hS.1 hT.1, ?_⟩
  rw [Set.disjoint_left]
  rintro x (hx | hx) ⟨hx₂, hxM⟩
  · exact Set.disjoint_left.mp hS.2 hx hx₂
  · exact Set.disjoint_left.mp hT.2 hx hxM

/-- Enlarging the separator class preserves separability. -/
theorem separableBy_mono_class {C D : Set (Set α)} {L₁ L₂ : Set α}
    (hCD : C ⊆ D) (h : SeparableBy C L₁ L₂) : SeparableBy D L₁ L₂ := by
  obtain ⟨S, hS, hsep⟩ := h
  exact ⟨S, hCD hS, hsep⟩

/-- Projection obstruction: a separator factoring through `f` cannot
split two words with the same `f`-image.  Instantiated with the
untimed projection, timing information is essential. -/
theorem not_separates_preimage_of_eq {β : Type*} (f : α → β)
    {T : Set β} {L₁ L₂ : Set α} {x y : α}
    (hxy : f x = f y) (hx : x ∈ L₁) (hy : y ∈ L₂) :
    ¬ Separates (f ⁻¹' T) L₁ L₂ := by
  rintro ⟨hsub, hdisj⟩
  exact Set.disjoint_left.mp hdisj (by show f y ∈ T; rw [← hxy]; exact hsub hx) hy

end SeparatorAlgebra

section Threshold

/-- A one-clock threshold `t ≤ c` separates timestamps below it from
timestamps above it. -/
theorem separates_Iic_of_le_lt {A B : Set ℝ} {c : ℝ}
    (hA : ∀ a ∈ A, a ≤ c) (hB : ∀ b ∈ B, c < b) :
    Separates (Set.Iic c) A B := by
  refine ⟨fun a ha => hA a ha, ?_⟩
  rw [Set.disjoint_left]
  intro x hx hxB
  exact not_lt.mpr hx (hB x hxB)

/-- Conversely a threshold separator forces every `A`-timestamp below
every `B`-timestamp. -/
theorem lt_of_separates_Iic {A B : Set ℝ} {c : ℝ}
    (h : Separates (Set.Iic c) A B) :
    ∀ a ∈ A, ∀ b ∈ B, a < b := by
  intro a ha b hb
  have ha' : a ≤ c := h.1 ha
  have hb' : b ∉ Set.Iic c :=
    fun hbI => Set.disjoint_left.mp h.2 hbI hb
  simp only [Set.mem_Iic, not_le] at hb'
  linarith

/-- Finite nonempty timestamp sets with all of `A` below all of `B`
have a threshold separator, namely `max A`. -/
theorem exists_separates_Iic_finset {A B : Finset ℝ} (hA : A.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ c, Separates (Set.Iic c) (A : Set ℝ) (B : Set ℝ) := by
  refine ⟨A.max' hA, separates_Iic_of_le_lt ?_ ?_⟩
  · intro a ha
    exact A.le_max' a (Finset.mem_coe.mp ha)
  · intro b hb
    exact h (A.max' hA) (A.max'_mem hA) b (Finset.mem_coe.mp hb)

end Threshold

section DeterministicAutomaton

variable {Q Sym : Type*}

/-- Run of a complete deterministic automaton. -/
def run (δ : Q → Sym → Q) (q : Q) (w : List Sym) : Q :=
  w.foldl δ q

theorem run_nil (δ : Q → Sym → Q) (q : Q) : run δ q [] = q := rfl

theorem run_cons (δ : Q → Sym → Q) (q : Q) (a : Sym) (w : List Sym) :
    run δ q (a :: w) = run δ (δ q a) w := rfl

theorem run_append (δ : Q → Sym → Q) (q : Q) (u v : List Sym) :
    run δ q (u ++ v) = run δ (run δ q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (q := δ q a)

/-- Language of a complete deterministic automaton. -/
def lang (δ : Q → Sym → Q) (q₀ : Q) (F : Set Q) : Set (List Sym) :=
  {w | run δ q₀ w ∈ F}

/-- Complementation by swapping final states, valid because the
transition function is complete and deterministic. -/
theorem lang_compl (δ : Q → Sym → Q) (q₀ : Q) (F : Set Q) :
    lang δ q₀ Fᶜ = (lang δ q₀ F)ᶜ := by
  ext w
  simp [lang]

/-- A deterministic-automaton separator complements to a separator
for the swapped languages. -/
theorem separates_lang_compl {δ : Q → Sym → Q} {q₀ : Q} {F : Set Q}
    {L₁ L₂ : Set (List Sym)} (h : Separates (lang δ q₀ F) L₁ L₂) :
    Separates (lang δ q₀ Fᶜ) L₂ L₁ := by
  rw [lang_compl]
  exact separates_compl h

end DeterministicAutomaton

section Clocks

variable {X : Type*} [DecidableEq X]

/-- Delaying a clock valuation by `d`. -/
def delay (v : X → ℝ) (d : ℝ) : X → ℝ := fun x => v x + d

/-- Resetting one clock to zero. -/
def reset (v : X → ℝ) (x : X) : X → ℝ := Function.update v x 0

omit [DecidableEq X] in
theorem delay_zero (v : X → ℝ) : delay v 0 = v := by
  funext x; simp [delay]

omit [DecidableEq X] in
theorem delay_add (v : X → ℝ) (d e : ℝ) :
    delay (delay v d) e = delay v (d + e) := by
  funext x; simp [delay]; ring

theorem reset_self (v : X → ℝ) (x : X) : reset v x x = 0 := by
  simp [reset]

theorem reset_other {v : X → ℝ} {x y : X} (h : y ≠ x) :
    reset v x y = v y := by
  simp [reset, Function.update, h]

theorem delay_reset_self (v : X → ℝ) (x : X) (d : ℝ) :
    delay (reset v x) d x = d := by
  simp [delay, reset]

theorem delay_reset_other {v : X → ℝ} {x y : X} (h : y ≠ x) (d : ℝ) :
    delay (reset v x) d y = v y + d := by
  simp [delay, reset, Function.update, h]

omit [DecidableEq X] in
/-- A guard `x ≤ c` surviving a nonnegative delay already held. -/
theorem guard_le_of_delay {v : X → ℝ} {x : X} {c d : ℝ} (hd : 0 ≤ d)
    (h : delay v d x ≤ c) : v x ≤ c := by
  simp only [delay] at h
  linarith

omit [DecidableEq X] in
/-- A strict guard `c < x` is preserved by a nonnegative delay. -/
theorem guard_lt_delay {v : X → ℝ} {x : X} {c d : ℝ} (hd : 0 ≤ d)
    (h : c < v x) : c < delay v d x := by
  simp only [delay]
  linarith

end Clocks

section TimedWords

variable {Sym : Type*}

/-- A timed word: letters with timestamps. -/
abbrev TimedWord (Sym : Type*) := List (Sym × ℝ)

/-- Timestamps are nondecreasing along the word. -/
def MonotoneTimes (w : TimedWord Sym) : Prop :=
  w.Pairwise (fun p q => p.2 ≤ q.2)

theorem monotoneTimes_nil : MonotoneTimes ([] : TimedWord Sym) :=
  List.Pairwise.nil

theorem monotoneTimes_singleton (p : Sym × ℝ) :
    MonotoneTimes [p] :=
  List.pairwise_singleton _ _

theorem monotoneTimes_cons {p : Sym × ℝ} {w : TimedWord Sym} :
    MonotoneTimes (p :: w) ↔
      (∀ q ∈ w, p.2 ≤ q.2) ∧ MonotoneTimes w := by
  simp [MonotoneTimes, List.pairwise_cons]

/-- The untimed projection forgets all timestamps. -/
def untimed (w : TimedWord Sym) : List Sym := w.map Prod.fst

theorem untimed_cons (p : Sym × ℝ) (w : TimedWord Sym) :
    untimed (p :: w) = p.1 :: untimed w := rfl

/-- No separator factoring through the untimed projection can split
two timed words with the same untimed projection. -/
theorem not_separates_untimed_of_eq {T : Set (List Sym)}
    {L₁ L₂ : Set (TimedWord Sym)} {x y : TimedWord Sym}
    (hxy : untimed x = untimed y) (hx : x ∈ L₁) (hy : y ∈ L₂) :
    ¬ Separates (untimed ⁻¹' T) L₁ L₂ :=
  not_separates_preimage_of_eq untimed hxy hx hy

end TimedWords

/-- Combined subcase statement, explicitly non-progress. -/
theorem main_subcase :
    (∀ {α : Type*} {L₁ L₂ : Set α} {x : α}, x ∈ L₁ → x ∈ L₂ →
      ¬ ∃ S, Separates S L₁ L₂) ∧
    (∀ {A B : Finset ℝ}, A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, a < b) →
      ∃ c, Separates (Set.Iic c) (A : Set ℝ) (B : Set ℝ)) ∧
    (∀ {Q Sym : Type*} (δ : Q → Sym → Q) (q₀ : Q) (F : Set Q),
      lang δ q₀ Fᶜ = (lang δ q₀ F)ᶜ) := by
  refine ⟨fun h₁ h₂ => not_separates_of_mem_inter h₁ h₂,
    fun hA h => exists_separates_Iic_finset hA h,
    fun δ q₀ F => lang_compl δ q₀ F⟩

#print axioms not_separates_of_mem_inter
#print axioms separates_self_of_disjoint
#print axioms separableBy_univ_of_disjoint
#print axioms separates_compl
#print axioms separates_mono
#print axioms separates_inter
#print axioms separates_union
#print axioms separableBy_mono_class
#print axioms not_separates_preimage_of_eq
#print axioms separates_Iic_of_le_lt
#print axioms lt_of_separates_Iic
#print axioms exists_separates_Iic_finset
#print axioms run_append
#print axioms lang_compl
#print axioms separates_lang_compl
#print axioms delay_add
#print axioms reset_self
#print axioms delay_reset_self
#print axioms guard_le_of_delay
#print axioms guard_lt_delay
#print axioms monotoneTimes_cons
#print axioms not_separates_untimed_of_eq
#print axioms main_subcase

end TimedSeparabilitySubcases
