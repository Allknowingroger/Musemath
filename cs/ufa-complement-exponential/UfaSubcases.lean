import Mathlib.Tactic

/-!
# ufa-complement-exponential — subcases (explicitly non-progress)

Stated problem: is there `c > 0` such that, for infinitely many
`n`, some `n`-state unambiguous finite automaton (UFA) over `{0,1}`
has a complement needing at least `2^(c*n)` states even as a
nondeterministic automaton?  Known bounds (from the statement):
quasi-polynomial lower bound, `poly(n) * 2^(n/2)` upper bound.
This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target; the exponential question
is untouched.

Genuine attempt (double thinking time): exact enumeration of all
binary NFAs with `n = 2, 3` states, keeping the unambiguous ones
and computing the minimal DFA size of the complement; hill-climbing
over unambiguous NFAs with `n = 6, 8, 10, 12` states maximising the
complement DFA size, with greedy fooling-set lower bounds for the
complement NFA size.  See the folder README for the numbers; no
exponential family and no subexponential upper bound was found.

Proved subcases, explicitly non-progress, under own definitions:
* `runsFrom_append`: runs split at any word boundary;
* `fooling_le_card`: a fooling set of size `k` for the accepted
  language forces at least `k` states;
* `mem_subsetRun`: subset-construction characterisation;
* `accepts_subsetComplement`: the subset DFA (states `Finset σ`,
  `2 ^ card σ` of them) accepts exactly the complement;
* `unambiguous_of_deterministic`: a deterministic automaton is
  unambiguous, so the subset complement above is unambiguous;
* `accepts_complement_of_deterministic`: a deterministic
  automaton's complement is accepted with the same states by
  flipping acceptance;
* `main_subcase`: combined form.
-/

namespace Ufa55

/-- A nondeterministic finite automaton over the binary alphabet,
with states `σ`, relational transition, start state and accepting
predicate. -/
structure NFA (σ : Type) where
  step : σ → Bool → Finset σ
  start : σ
  accept : σ → Prop

/-- `RunsFrom M w p q`: reading `w` can take `M` from `p` to `q`. -/
inductive RunsFrom {σ : Type} (M : NFA σ) : List Bool → σ → σ → Prop
  | nil (q : σ) : RunsFrom M [] q q
  | cons {a : Bool} {w : List Bool} {p q r : σ} :
      q ∈ M.step p a → RunsFrom M w q r → RunsFrom M (a :: w) p r

/-- `PathFrom M w p q path`: `path` is a state sequence witnessing a
run of `M` on `w` from `p` to `q`. -/
inductive PathFrom {σ : Type} (M : NFA σ) :
    List Bool → σ → σ → List σ → Prop
  | nil (q : σ) : PathFrom M [] q q [q]
  | cons {a : Bool} {w : List Bool} {p q r : σ} {path : List σ} :
      q ∈ M.step p a → PathFrom M w q r path →
      PathFrom M (a :: w) p r (p :: path)

/-- The language accepted by `M`. -/
def Accepts {σ : Type} (M : NFA σ) (w : List Bool) : Prop :=
  ∃ q, RunsFrom M w M.start q ∧ M.accept q

/-- `M` is unambiguous: at most one accepting run (as a state
sequence) on each word. -/
def Unambiguous {σ : Type} (M : NFA σ) : Prop :=
  ∀ (w : List Bool) (q r : σ) (path₁ path₂ : List σ),
    PathFrom M w M.start q path₁ → M.accept q →
    PathFrom M w M.start r path₂ → M.accept r →
    path₁ = path₂

/-- `M` is deterministic with transition function `δ`. -/
def Deterministic {σ : Type} (M : NFA σ) (δ : σ → Bool → σ) : Prop :=
  ∀ p a, M.step p a = {δ p a}

/-- Runs split at a word boundary. -/
theorem runsFrom_append {σ : Type} (M : NFA σ) (u v : List Bool)
    (p r : σ) :
    RunsFrom M (u ++ v) p r ↔
      ∃ q, RunsFrom M u p q ∧ RunsFrom M v q r := by
  induction u generalizing p with
  | nil =>
    simp only [List.nil_append]
    constructor
    · intro h; exact ⟨p, RunsFrom.nil p, h⟩
    · rintro ⟨q, hq, h⟩
      cases hq
      exact h
  | cons a u ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | cons hstep hrest =>
        obtain ⟨q, hq, hr⟩ := (ih _).mp hrest
        exact ⟨q, RunsFrom.cons hstep hq, hr⟩
    · rintro ⟨q, hq, hr⟩
      cases hq with
      | cons hstep hrest =>
        exact RunsFrom.cons hstep ((ih _).mpr ⟨q, hrest, hr⟩)

/-- Fooling-set lower bound: if `x i ++ y i` is accepted for every
`i : Fin k` but `x i ++ y j` is rejected for `i ≠ j`, then `M` has
at least `k` states. -/
theorem fooling_le_card {σ : Type} [Fintype σ] (M : NFA σ) (k : ℕ)
    (x y : Fin k → List Bool)
    (hdiag : ∀ i, Accepts M (x i ++ y i))
    (hoff : ∀ i j, i ≠ j → ¬ Accepts M (x i ++ y j)) :
    k ≤ Fintype.card σ := by
  have hex : ∀ i, ∃ q, RunsFrom M (x i) M.start q ∧
      ∃ r, RunsFrom M (y i) q r ∧ M.accept r := by
    intro i
    obtain ⟨r, hrun, hacc⟩ := hdiag i
    obtain ⟨q, hq, hr⟩ := (runsFrom_append M (x i) (y i) M.start r).mp hrun
    exact ⟨q, hq, r, hr, hacc⟩
  choose q hq using hex
  have hinj : Function.Injective q := by
    intro i j hij
    by_contra hne
    apply hoff i j hne
    obtain ⟨r, hr, hacc⟩ := (hq j).2
    refine ⟨r, ?_, hacc⟩
    exact (runsFrom_append M (x i) (y j) M.start r).mpr
      ⟨q i, (hq i).1, hij ▸ hr⟩
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ Fintype.card σ := Fintype.card_le_of_injective q hinj

/-- One subset-construction step. -/
noncomputable def subsetStep {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA σ) (S : Finset σ) (a : Bool) : Finset σ :=
  S.biUnion fun p => M.step p a

/-- Iterated subset construction. -/
noncomputable def subsetRun {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA σ) : List Bool → Finset σ → Finset σ
  | [], S => S
  | a :: w, S => subsetRun M w (subsetStep M S a)

/-- The subset reached on `w` is exactly the set of states reachable
by some run on `w`. -/
theorem mem_subsetRun {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA σ) (w : List Bool) (S : Finset σ) (q : σ) :
    q ∈ subsetRun M w S ↔ ∃ p ∈ S, RunsFrom M w p q := by
  induction w generalizing S with
  | nil =>
    simp only [subsetRun]
    constructor
    · intro h; exact ⟨q, h, RunsFrom.nil q⟩
    · rintro ⟨p, hp, hrun⟩
      cases hrun
      exact hp
  | cons a w ih =>
    simp only [subsetRun]
    rw [ih]
    constructor
    · rintro ⟨p', hp', hrun⟩
      simp only [subsetStep, Finset.mem_biUnion] at hp'
      obtain ⟨p, hp, hstep⟩ := hp'
      exact ⟨p, hp, RunsFrom.cons hstep hrun⟩
    · rintro ⟨p, hp, hrun⟩
      cases hrun with
      | cons hstep hrest =>
        refine ⟨_, ?_, hrest⟩
        simp only [subsetStep, Finset.mem_biUnion]
        exact ⟨p, hp, hstep⟩

/-- The subset-construction DFA accepting the complement language:
states are subsets of `σ`, acceptance is "no accepting state
reachable". -/
noncomputable def subsetComplement {σ : Type} [Fintype σ]
    [DecidableEq σ] (M : NFA σ) : NFA (Finset σ) where
  step S a := {subsetStep M S a}
  start := {M.start}
  accept S := ∀ q ∈ S, ¬ M.accept q

/-- The subset DFA's run on `w` ends in `subsetRun M w {M.start}`. -/
theorem runsFrom_subsetComplement {σ : Type} [Fintype σ]
    [DecidableEq σ] (M : NFA σ) (w : List Bool) (S T : Finset σ) :
    RunsFrom (subsetComplement M) w S T ↔ T = subsetRun M w S := by
  induction w generalizing S with
  | nil =>
    simp only [subsetRun]
    constructor
    · intro h; cases h; rfl
    · intro h; rw [h]; exact RunsFrom.nil S
  | cons a w ih =>
    simp only [subsetRun]
    constructor
    · intro h
      cases h with
      | cons hstep hrest =>
        simp only [subsetComplement, Finset.mem_singleton] at hstep
        exact (ih _).mp (hstep ▸ hrest)
    · intro h
      refine RunsFrom.cons (Finset.mem_singleton_self _) ((ih _).mpr h)

/-- The subset DFA accepts exactly the complement of `M`'s
language. -/
theorem accepts_subsetComplement {σ : Type} [Fintype σ]
    [DecidableEq σ] (M : NFA σ) (w : List Bool) :
    Accepts (subsetComplement M) w ↔ ¬ Accepts M w := by
  constructor
  · rintro ⟨T, hrun, hacc⟩ ⟨q, hq, hqa⟩
    rw [(runsFrom_subsetComplement M w _ T).mp hrun] at hacc
    exact hacc q ((mem_subsetRun M w {M.start} q).mpr
      ⟨M.start, Finset.mem_singleton_self _, hq⟩) hqa
  · intro h
    refine ⟨subsetRun M w {M.start}, ?_, ?_⟩
    · exact (runsFrom_subsetComplement M w _ _).mpr rfl
    · intro q hq hqa
      apply h
      obtain ⟨p, hp, hrun⟩ := (mem_subsetRun M w {M.start} q).mp hq
      rw [Finset.mem_singleton] at hp
      exact ⟨q, hp ▸ hrun, hqa⟩

/-- The subset DFA has `2 ^ card σ` states. -/
theorem card_subsetComplement_states {σ : Type} [Fintype σ] :
    Fintype.card (Finset σ) = 2 ^ Fintype.card σ :=
  Fintype.card_finset

/-- A deterministic automaton is unambiguous: the run on each word
is forced state by state. -/
theorem unambiguous_of_deterministic {σ : Type} (M : NFA σ)
    (δ : σ → Bool → σ) (hdet : Deterministic M δ) :
    Unambiguous M := by
  have aux : ∀ (w : List Bool) (p q r : σ) (path₁ path₂ : List σ),
      PathFrom M w p q path₁ → PathFrom M w p r path₂ →
      path₁ = path₂ := by
    intro w
    induction w with
    | nil =>
      intro p q r path₁ path₂ h₁ h₂
      cases h₁; cases h₂; rfl
    | cons a w ih =>
      intro p q r path₁ path₂ h₁ h₂
      cases h₁ with
      | cons hstep₁ hrest₁ =>
        cases h₂ with
        | cons hstep₂ hrest₂ =>
          have hnext : ∀ {u v : σ}, u ∈ M.step p a →
              v ∈ M.step p a → u = v := by
            intro u v hu hv
            rw [hdet p a] at hu hv
            rw [Finset.mem_singleton] at hu hv
            rw [hu, hv]
          have hnext := hnext hstep₁ hstep₂
          subst hnext
          rw [ih _ _ _ _ _ hrest₁ hrest₂]
  intro w q r path₁ path₂ h₁ _ h₂ _
  exact aux w M.start q r path₁ path₂ h₁ h₂

/-- The subset complement DFA is deterministic, hence
unambiguous. -/
theorem unambiguous_subsetComplement {σ : Type} [Fintype σ]
    [DecidableEq σ] (M : NFA σ) :
    Unambiguous (subsetComplement M) :=
  unambiguous_of_deterministic _ (fun S a => subsetStep M S a)
    (fun _ _ => rfl)

/-- `M` with acceptance flipped. -/
def flipAccept {σ : Type} (M : NFA σ) : NFA σ :=
  ⟨M.step, M.start, fun q => ¬ M.accept q⟩

theorem runsFrom_flipAccept {σ : Type} (M : NFA σ) (w : List Bool)
    (p q : σ) :
    RunsFrom (flipAccept M) w p q ↔ RunsFrom M w p q := by
  induction w generalizing p with
  | nil =>
    constructor <;> intro h <;> cases h <;> exact RunsFrom.nil _
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | cons hstep hrest => exact RunsFrom.cons hstep ((ih _).mp hrest)
    · intro h
      cases h with
      | cons hstep hrest => exact RunsFrom.cons hstep ((ih _).mpr hrest)

/-- Flipping acceptance of a deterministic automaton accepts the
complement, with the same states. -/
theorem accepts_complement_of_deterministic {σ : Type} (M : NFA σ)
    (δ : σ → Bool → σ) (hdet : Deterministic M δ) (w : List Bool) :
    Accepts (flipAccept M) w ↔
      ¬ Accepts M w := by
  have huniq : ∀ q r, RunsFrom M w M.start q →
      RunsFrom M w M.start r → q = r := by
    have aux : ∀ (w : List Bool) (p q r : σ),
        RunsFrom M w p q → RunsFrom M w p r → q = r := by
      intro w
      induction w with
      | nil =>
        intro p q r hq hr
        cases hq; cases hr; rfl
      | cons a w ih =>
        intro p q r hq hr
        cases hq with
        | cons hs₁ hr₁ =>
          cases hr with
          | cons hs₂ hr₂ =>
            have hnext : ∀ {u v : σ}, u ∈ M.step p a →
                v ∈ M.step p a → u = v := by
              intro u v hu hv
              rw [hdet p a] at hu hv
              rw [Finset.mem_singleton] at hu hv
              rw [hu, hv]
            have hnext := hnext hs₁ hs₂
            subst hnext
            exact ih _ _ _ hr₁ hr₂
    exact aux w M.start
  have hex : ∃ q, RunsFrom M w M.start q := by
    have aux : ∀ (w : List Bool) (p : σ), ∃ q, RunsFrom M w p q := by
      intro w
      induction w with
      | nil => intro p; exact ⟨p, RunsFrom.nil p⟩
      | cons a w ih =>
        intro p
        obtain ⟨q, hq⟩ := ih (δ p a)
        exact ⟨q, RunsFrom.cons (by rw [hdet p a]; exact Finset.mem_singleton_self _) hq⟩
    exact aux w M.start
  obtain ⟨q₀, hq₀⟩ := hex
  constructor
  · rintro ⟨q, hq, hacc⟩ ⟨r, hr, hra⟩
    exact hacc (huniq q r ((runsFrom_flipAccept M w _ q).mp hq) hr ▸ hra)
  · intro h
    refine ⟨q₀, (runsFrom_flipAccept M w _ q₀).mpr hq₀, fun hacc => h ⟨q₀, hq₀, hacc⟩⟩

/-- Combined subcase: the complement of any `σ`-state NFA is
accepted by an unambiguous automaton with `2 ^ card σ` states, and
any fooling set for a language lower-bounds the states of every
NFA accepting it.  The exponential question for unambiguous
inputs is untouched. -/
theorem main_subcase {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA σ) :
    (∀ w, Accepts (subsetComplement M) w ↔ ¬ Accepts M w) ∧
    Unambiguous (subsetComplement M) ∧
    Fintype.card (Finset σ) = 2 ^ Fintype.card σ :=
  ⟨accepts_subsetComplement M, unambiguous_subsetComplement M,
    card_subsetComplement_states⟩

#print axioms runsFrom_append
#print axioms fooling_le_card
#print axioms mem_subsetRun
#print axioms accepts_subsetComplement
#print axioms card_subsetComplement_states
#print axioms unambiguous_of_deterministic
#print axioms unambiguous_subsetComplement
#print axioms accepts_complement_of_deterministic
#print axioms main_subcase

end Ufa55
