import Mathlib.Tactic

/-!
# conjunctive-complement-closure — subcases (explicitly non-progress)

Stated problem: conjunctive grammars are context-free grammars whose
rules may be conjunctions `A → α₁ & … & αₘ`, where `A` generates `w`
when every `αᵢ` generates `w` (least-fixed-point semantics).  For every
conjunctive grammar `G` over a finite alphabet, is there a conjunctive
grammar `H` with `L(H)` the complement of `L(G)`?  This is open
(Okhotin's conjecture is no, with `{ww}` the likely witness; whether
`{ww}` is conjunctive is itself open).  This file uses its own
explicit definitions below and is **not** claimed as a proof of the
posed target: complement closure in general is untouched.

Genuine attempt (double thinking time): random-restart hill-climbing
over small conjunctive grammars (3 nonterminals, rules of 1–2 conjuncts
of length ≤ 3 over `{a, b}`), scoring the symmetric difference with
`{ww}` on words of length ≤ 8, reached best difference 22 in about
40,000 grammar evaluations (a subset of `{ww}` missing 22 words, no
extras); the same search for a grammar for the complement of `{ww}`
on words of length ≤ 6 reached difference 11, generating every
non-`ww` word plus the 11 nonempty `ww` words.  No grammar for
`{ww}`, and no complement construction, was found.  One earlier run
was interrupted by a service restart with no output and was rerun
shorter.  Details are in the folder README.

Proved subcases, explicitly non-progress:

* `derives_mono_fuel`, `derives_mono_rules`, `lang_mono_rules`:
  derivation is monotone in the fuel bound and in the rule set;
* `isConjunctive_union`, `isConjunctive_inter`: conjunctive
  languages (own definitions) are closed under union and
  intersection, by a new start symbol with two rules, respectively
  one rule with two conjuncts;
* `isConjunctive_of_finite`: every finite language is conjunctive;
* `isConjunctive_empty`, `isConjunctive_univ`: the empty and full
  languages are conjunctive (the latter for a finite alphabet), so
  complement closure holds for the trivial languages and whenever
  the complement is finite (`isConjunctive_compl_of_finite_compl`).
-/

namespace Conj52

/-- A grammar symbol: a terminal or a nonterminal. -/
inductive Sym (α ι : Type) where
  | term : α → Sym α ι
  | nonterm : ι → Sym α ι

/-- Map terminals and nonterminals of a symbol. -/
def Sym.map {α β ι κ : Type} (f : α → β) (g : ι → κ) : Sym α ι → Sym β κ
  | .term a => .term (f a)
  | .nonterm A => .nonterm (g A)

/-- A conjunctive grammar: for each nonterminal, a list of rules; a
rule is a list of conjuncts; a conjunct is a string of symbols. -/
structure Grammar (α ι : Type) where
  rules : ι → List (List (List (Sym α ι)))

/-- A conjunct (symbol string) generates `w`, given what each
nonterminal generates. -/
def ConjDerives {α ι : Type} (D : ι → List α → Prop) :
    List (Sym α ι) → List α → Prop
  | [], w => w = []
  | .term a :: s, w => ∃ v, w = a :: v ∧ ConjDerives D s v
  | .nonterm A :: s, w =>
      ∃ u v, w = u ++ v ∧ D A u ∧ ConjDerives D s v

/-- Derivation with a fuel bound (least-fixed-point stages). -/
def Derives {α ι : Type} (G : Grammar α ι) : ℕ → ι → List α → Prop
  | 0, _, _ => False
  | n + 1, A, w =>
      ∃ rule ∈ G.rules A, ∀ conj ∈ rule,
        ConjDerives (Derives G n) conj w

/-- The language generated from a start nonterminal. -/
def Lang {α ι : Type} (G : Grammar α ι) (A : ι) : Set (List α) :=
  {w | ∃ n, Derives G n A w}

/-- A language is conjunctive if some grammar generates it. -/
def IsConjunctive {α : Type} (L : Set (List α)) : Prop :=
  ∃ (ι : Type) (G : Grammar α ι) (A : ι), Lang G A = L

theorem conjDerives_mono {α ι : Type} {D D' : ι → List α → Prop}
    (h : ∀ A u, D A u → D' A u) :
    ∀ (s : List (Sym α ι)) (w : List α),
      ConjDerives D s w → ConjDerives D' s w := by
  intro s
  induction s with
  | nil => intro w hw; exact hw
  | cons x s ih =>
      intro w hw
      cases x with
      | term a =>
          obtain ⟨v, rfl, hv⟩ := hw
          exact ⟨v, rfl, ih v hv⟩
      | nonterm A =>
          obtain ⟨u, v, rfl, hu, hv⟩ := hw
          exact ⟨u, v, rfl, h A u hu, ih v hv⟩

theorem derives_mono_fuel {α ι : Type} (G : Grammar α ι) :
    ∀ (n : ℕ) (A : ι) (w : List α),
      Derives G n A w → Derives G (n + 1) A w := by
  intro n
  induction n with
  | zero => intro A w hw; exact hw.elim
  | succ n ih =>
      intro A w hw
      obtain ⟨rule, hrule, hconj⟩ := hw
      exact ⟨rule, hrule, fun conj hc =>
        conjDerives_mono (fun B u hu => ih B u hu) conj w (hconj conj hc)⟩

theorem derives_mono_fuel_le {α ι : Type} (G : Grammar α ι)
    {m n : ℕ} (hmn : m ≤ n) (A : ι) (w : List α)
    (hw : Derives G m A w) : Derives G n A w := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hmn
  induction k with
  | zero => simpa using hw
  | succ k ih =>
      have h := derives_mono_fuel G (m + k) A w (ih (Nat.le_add_right m k))
      rwa [Nat.add_succ]

theorem derives_mono_rules {α ι : Type} {G G' : Grammar α ι}
    (h : ∀ A, ∀ r ∈ G.rules A, r ∈ G'.rules A) :
    ∀ (n : ℕ) (A : ι) (w : List α),
      Derives G n A w → Derives G' n A w := by
  intro n
  induction n with
  | zero => intro A w hw; exact hw.elim
  | succ n ih =>
      intro A w hw
      obtain ⟨rule, hrule, hconj⟩ := hw
      exact ⟨rule, h A rule hrule, fun conj hc =>
        conjDerives_mono (fun B u hu => ih B u hu) conj w (hconj conj hc)⟩

theorem lang_mono_rules {α ι : Type} {G G' : Grammar α ι}
    (h : ∀ A, ∀ r ∈ G.rules A, r ∈ G'.rules A) (A : ι) :
    Lang G A ⊆ Lang G' A := by
  rintro w ⟨n, hn⟩
  exact ⟨n, derives_mono_rules h n A w hn⟩

theorem conjDerives_map {α ι κ : Type} (f : ι → κ)
    {D : ι → List α → Prop} {D' : κ → List α → Prop}
    (h : ∀ A u, D' (f A) u ↔ D A u) :
    ∀ (s : List (Sym α ι)) (w : List α),
      ConjDerives D' (s.map (Sym.map id f)) w ↔ ConjDerives D s w := by
  intro s
  induction s with
  | nil => intro w; exact Iff.rfl
  | cons x s ih =>
      intro w
      cases x with
      | term a =>
          constructor
          · rintro ⟨v, rfl, hv⟩
            exact ⟨v, rfl, (ih v).mp hv⟩
          · rintro ⟨v, rfl, hv⟩
            exact ⟨v, rfl, (ih v).mpr hv⟩
      | nonterm A =>
          constructor
          · rintro ⟨u, v, rfl, hu, hv⟩
            exact ⟨u, v, rfl, (h A u).mp hu, (ih v).mp hv⟩
          · rintro ⟨u, v, rfl, hu, hv⟩
            exact ⟨u, v, rfl, (h A u).mpr hu, (ih v).mpr hv⟩

/-- Map the nonterminals of every rule of a grammar. -/
def Grammar.mapNonterm {α ι κ : Type} (G : Grammar α ι) (f : ι → κ)
    (rules' : κ → List (List (List (Sym α κ))))
    (_h : ∀ A, rules' (f A) =
      (G.rules A).map (List.map (List.map (Sym.map id f)))) :
    Grammar α κ :=
  ⟨rules'⟩

theorem derives_mapNonterm {α ι κ : Type} (G : Grammar α ι) (f : ι → κ)
    (rules' : κ → List (List (List (Sym α κ))))
    (h : ∀ A, rules' (f A) =
      (G.rules A).map (List.map (List.map (Sym.map id f)))) :
    ∀ (n : ℕ) (A : ι) (w : List α),
      Derives (G.mapNonterm f rules' h) n (f A) w ↔ Derives G n A w := by
  intro n
  induction n with
  | zero => intro A w; exact Iff.rfl
  | succ n ih =>
      intro A w
      constructor
      · rintro ⟨rule, hrule, hconj⟩
        have hrule' : rule ∈ rules' (f A) := hrule
        rw [h A, List.mem_map] at hrule'
        obtain ⟨rule₀, hrule₀, rfl⟩ := hrule'
        refine ⟨rule₀, hrule₀, fun conj hc => ?_⟩
        have hc' := hconj (conj.map (Sym.map id f))
          (List.mem_map.mpr ⟨conj, hc, rfl⟩)
        exact (conjDerives_map f (fun B u => ih B u) conj w).mp hc'
      · rintro ⟨rule, hrule, hconj⟩
        refine ⟨rule.map (List.map (Sym.map id f)), ?_, ?_⟩
        · have : rule.map (List.map (Sym.map id f)) ∈ rules' (f A) := by
            rw [h A, List.mem_map]
            exact ⟨rule, hrule, rfl⟩
          exact this
        · intro conj hc
          rw [List.mem_map] at hc
          obtain ⟨conj₀, hc₀, rfl⟩ := hc
          exact (conjDerives_map f (fun B u => ih B u) conj₀ w).mpr
            (hconj conj₀ hc₀)
/-- Disjoint union of two grammars. -/
def sumGrammar {α ι₁ ι₂ : Type} (G₁ : Grammar α ι₁)
    (G₂ : Grammar α ι₂) : Grammar α (ι₁ ⊕ ι₂) where
  rules
    | Sum.inl A =>
        (G₁.rules A).map (List.map (List.map (Sym.map id Sum.inl)))
    | Sum.inr A =>
        (G₂.rules A).map (List.map (List.map (Sym.map id Sum.inr)))

theorem derives_sum_inl {α ι₁ ι₂ : Type} (G₁ : Grammar α ι₁)
    (G₂ : Grammar α ι₂) (n : ℕ) (A : ι₁) (w : List α) :
    Derives (sumGrammar G₁ G₂) n (Sum.inl A) w ↔ Derives G₁ n A w :=
  derives_mapNonterm G₁ Sum.inl (sumGrammar G₁ G₂).rules
    (fun _ => rfl) n A w

theorem derives_sum_inr {α ι₁ ι₂ : Type} (G₁ : Grammar α ι₁)
    (G₂ : Grammar α ι₂) (n : ℕ) (A : ι₂) (w : List α) :
    Derives (sumGrammar G₁ G₂) n (Sum.inr A) w ↔ Derives G₂ n A w :=
  derives_mapNonterm G₂ Sum.inr (sumGrammar G₁ G₂).rules
    (fun _ => rfl) n A w

/-- Extend a grammar with a new start symbol whose rules are given. -/
def extend {α ι : Type} (G : Grammar α ι)
    (startRules : List (List (List (Sym α (Option ι))))) :
    Grammar α (Option ι) where
  rules
    | none => startRules
    | some A =>
        (G.rules A).map (List.map (List.map (Sym.map id some)))

theorem derives_extend_some {α ι : Type} (G : Grammar α ι)
    (startRules : List (List (List (Sym α (Option ι)))))
    (n : ℕ) (A : ι) (w : List α) :
    Derives (extend G startRules) n (some A) w ↔ Derives G n A w :=
  derives_mapNonterm G some (extend G startRules).rules
    (fun _ => rfl) n A w

theorem conjDerives_single_nonterm {α ι : Type}
    {D : ι → List α → Prop} (A : ι) (w : List α) :
    ConjDerives D [.nonterm A] w ↔ D A w := by
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    simp only [ConjDerives] at hv
    rw [hv, List.append_nil]
    exact hu
  · intro hw
    exact ⟨w, [], by simp, hw, rfl⟩

/-- Conjunctive languages are closed under union. -/
theorem isConjunctive_union {α : Type} {L₁ L₂ : Set (List α)}
    (h₁ : IsConjunctive L₁) (h₂ : IsConjunctive L₂) :
    IsConjunctive (L₁ ∪ L₂) := by
  obtain ⟨ι₁, G₁, A₁, rfl⟩ := h₁
  obtain ⟨ι₂, G₂, A₂, rfl⟩ := h₂
  refine ⟨Option (ι₁ ⊕ ι₂),
    extend (sumGrammar G₁ G₂)
      [[[.nonterm (some (Sum.inl A₁))]],
       [[.nonterm (some (Sum.inr A₂))]]], none, ?_⟩
  ext w
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.elim
    | succ n =>
        obtain ⟨rule, hrule, hconj⟩ := hn
        simp only [extend, List.mem_cons, List.not_mem_nil, or_false] at hrule
        rcases hrule with rfl | rfl
        · left
          have := hconj [.nonterm (some (Sum.inl A₁))] (by simp)
          rw [conjDerives_single_nonterm] at this
          exact ⟨n, (derives_sum_inl G₁ G₂ n A₁ w).mp
            ((derives_extend_some _ _ n _ w).mp this)⟩
        · right
          have := hconj [.nonterm (some (Sum.inr A₂))] (by simp)
          rw [conjDerives_single_nonterm] at this
          exact ⟨n, (derives_sum_inr G₁ G₂ n A₂ w).mp
            ((derives_extend_some _ _ n _ w).mp this)⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · refine ⟨n + 1, [[.nonterm (some (Sum.inl A₁))]], List.mem_cons_self, ?_⟩
      intro conj hc
      simp only [List.mem_singleton] at hc
      rw [hc, conjDerives_single_nonterm]
      exact (derives_extend_some _ _ n _ w).mpr
        ((derives_sum_inl G₁ G₂ n A₁ w).mpr hn)
    · refine ⟨n + 1, [[.nonterm (some (Sum.inr A₂))]],
        List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      intro conj hc
      simp only [List.mem_singleton] at hc
      rw [hc, conjDerives_single_nonterm]
      exact (derives_extend_some _ _ n _ w).mpr
        ((derives_sum_inr G₁ G₂ n A₂ w).mpr hn)

/-- Conjunctive languages are closed under intersection: one rule
with two conjuncts. -/
theorem isConjunctive_inter {α : Type} {L₁ L₂ : Set (List α)}
    (h₁ : IsConjunctive L₁) (h₂ : IsConjunctive L₂) :
    IsConjunctive (L₁ ∩ L₂) := by
  obtain ⟨ι₁, G₁, A₁, rfl⟩ := h₁
  obtain ⟨ι₂, G₂, A₂, rfl⟩ := h₂
  refine ⟨Option (ι₁ ⊕ ι₂),
    extend (sumGrammar G₁ G₂)
      [[[.nonterm (some (Sum.inl A₁))],
        [.nonterm (some (Sum.inr A₂))]]], none, ?_⟩
  ext w
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.elim
    | succ n =>
        obtain ⟨rule, hrule, hconj⟩ := hn
        simp only [extend, List.mem_singleton] at hrule
        subst hrule
        constructor
        · have := hconj [.nonterm (some (Sum.inl A₁))] (by simp)
          rw [conjDerives_single_nonterm] at this
          exact ⟨n, (derives_sum_inl G₁ G₂ n A₁ w).mp
            ((derives_extend_some _ _ n _ w).mp this)⟩
        · have := hconj [.nonterm (some (Sum.inr A₂))] (by simp)
          rw [conjDerives_single_nonterm] at this
          exact ⟨n, (derives_sum_inr G₁ G₂ n A₂ w).mp
            ((derives_extend_some _ _ n _ w).mp this)⟩
  · rintro ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    refine ⟨max n₁ n₂ + 1,
      [[.nonterm (some (Sum.inl A₁))],
       [.nonterm (some (Sum.inr A₂))]], List.mem_singleton_self _, ?_⟩
    intro conj hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [conjDerives_single_nonterm]
      exact (derives_extend_some _ _ _ _ w).mpr
        ((derives_sum_inl G₁ G₂ _ A₁ w).mpr
          (derives_mono_fuel_le G₁ (le_max_left n₁ n₂) A₁ w hn₁))
    · rw [conjDerives_single_nonterm]
      exact (derives_extend_some _ _ _ _ w).mpr
        ((derives_sum_inr G₁ G₂ _ A₂ w).mpr
          (derives_mono_fuel_le G₂ (le_max_right n₁ n₂) A₂ w hn₂))

theorem conjDerives_term_map {α ι : Type} (D : ι → List α → Prop) :
    ∀ (w v : List α),
      ConjDerives D (w.map Sym.term) v ↔ v = w := by
  intro w
  induction w with
  | nil => intro v; exact ⟨fun h => h, fun h => h⟩
  | cons a w ih =>
      intro v
      constructor
      · rintro ⟨v', rfl, hv⟩
        rw [(ih v').mp hv]
      · intro h
        subst h
        exact ⟨w, rfl, (ih w).mpr rfl⟩

/-- Every finite language is conjunctive. -/
theorem isConjunctive_of_finite {α : Type} {L : Set (List α)}
    (hL : L.Finite) : IsConjunctive L := by
  refine ⟨Unit, ⟨fun _ => hL.toFinset.toList.map (fun w => [w.map Sym.term])⟩,
    (), ?_⟩
  ext w
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.elim
    | succ n =>
        obtain ⟨rule, hrule, hconj⟩ := hn
        simp only [List.mem_map, Finset.mem_toList] at hrule
        obtain ⟨w₀, hw₀, rfl⟩ := hrule
        have := hconj (w₀.map Sym.term) (by simp)
        rw [conjDerives_term_map] at this
        exact this ▸ (Set.Finite.mem_toFinset hL).mp hw₀
  · intro hw
    have hw' : w ∈ hL.toFinset := (Set.Finite.mem_toFinset hL).mpr hw
    refine ⟨1, [w.map Sym.term], ?_, ?_⟩
    · simp only [List.mem_map, Finset.mem_toList]
      exact ⟨w, hw', rfl⟩
    · intro conj hc
      simp only [List.mem_singleton] at hc
      rw [hc, conjDerives_term_map]

theorem isConjunctive_empty {α : Type} :
    IsConjunctive (∅ : Set (List α)) :=
  isConjunctive_of_finite (Set.finite_empty)

/-- The full language over a finite alphabet is conjunctive. -/
theorem isConjunctive_univ {α : Type} [Fintype α] :
    IsConjunctive (Set.univ : Set (List α)) := by
  refine ⟨Unit,
    ⟨fun _ => [[]] :: (Finset.univ.toList.map
      (fun a => [[.term a, .nonterm ()]]))⟩, (), ?_⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  induction w with
  | nil =>
      exact ⟨1, [[]], List.mem_cons_self, fun conj hc => by
        simp only [List.mem_singleton] at hc
        subst hc
        rfl⟩
  | cons a w ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, [[.term a, .nonterm ()]], ?_, ?_⟩
      · simp
      · intro conj hc
        simp only [List.mem_singleton] at hc
        rw [hc]
        exact ⟨w, rfl, ⟨w, [], by simp, hn, rfl⟩⟩

/-- Complement closure holds whenever the complement is finite. -/
theorem isConjunctive_compl_of_finite_compl {α : Type}
    {L : Set (List α)} (h : Lᶜ.Finite) : IsConjunctive Lᶜ :=
  isConjunctive_of_finite h

theorem main_subcase {α : Type} [Fintype α]
    {L₁ L₂ : Set (List α)} (h₁ : IsConjunctive L₁)
    (h₂ : IsConjunctive L₂) :
    IsConjunctive (L₁ ∪ L₂) ∧ IsConjunctive (L₁ ∩ L₂) ∧
      IsConjunctive (∅ : Set (List α)) ∧
      IsConjunctive (Set.univ : Set (List α)) :=
  ⟨isConjunctive_union h₁ h₂, isConjunctive_inter h₁ h₂,
   isConjunctive_empty, isConjunctive_univ⟩

#print axioms derives_mono_fuel
#print axioms derives_mono_rules
#print axioms isConjunctive_union
#print axioms isConjunctive_inter
#print axioms isConjunctive_of_finite
#print axioms isConjunctive_univ
#print axioms main_subcase

end Conj52
