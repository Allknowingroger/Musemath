import Mathlib.Tactic

/-!
# Certain answers under primary keys — subcases

Own explicit definitions. Explicitly non-progress: the dichotomy for
certain answers of conjunctive queries under primary keys is untouched.
An instance is a finite set of facts `(key, value)` for one relation
whose first attribute is a primary key. A repair is a maximal
consistent subset (one fact per key present). A query is modelled
abstractly as a property of a repair; it is certain if it holds in
every repair and possible if it holds in some repair. Proved: repairs
exist, and every fact lies in some repair; a consistent instance is
its own unique repair, so certainty collapses to truth in the instance;
certainty is monotone in the query and closed under conjunction,
possibility is closed under disjunction; a fact is certain iff its key
group is a singleton; a self-join asking for two different values at
one key is never possible; an existential fact at a present key is
certain; certainty of a monotone query follows from truth in one
repair contained in all others is false in general, but certainty
implies possibility whenever a repair exists.
-/

namespace Cqa

variable {α β : Type}

/-- Consistency with the primary key: one value per key. -/
def Consistent (I : Finset (α × β)) : Prop :=
  ∀ a b b', (a, b) ∈ I → (a, b') ∈ I → b = b'

/-- A repair: consistent subset keeping one fact for every key present. -/
def IsRepair (I R : Finset (α × β)) : Prop :=
  R ⊆ I ∧ Consistent R ∧ ∀ a b, (a, b) ∈ I → ∃ b', (a, b') ∈ R

/-- Certain answer: query holds in every repair. -/
def Certain (I : Finset (α × β)) (Q : Finset (α × β) → Prop) : Prop :=
  ∀ R, IsRepair I R → Q R

/-- Possible answer: query holds in some repair. -/
def Possible (I : Finset (α × β)) (Q : Finset (α × β) → Prop) : Prop :=
  ∃ R, IsRepair I R ∧ Q R

theorem consistent_empty : Consistent (∅ : Finset (α × β)) := by
  intro a b b' h; simp at h

theorem consistent_subset {I J : Finset (α × β)} (h : J ⊆ I)
    (hI : Consistent I) : Consistent J :=
  fun a b b' hb hb' => hI a b b' (h hb) (h hb')

/-- Every fact lies in some repair (choice-function construction). -/
theorem exists_repair_containing {I : Finset (α × β)} {a₀ : α} {b₀ : β}
    (h₀ : (a₀, b₀) ∈ I) : ∃ R, IsRepair I R ∧ (a₀, b₀) ∈ R := by
  classical
  -- choose a value for every key, forcing `b₀` at `a₀`
  have key : ∀ a : α, ∃ b : β, (a = a₀ → b = b₀) ∧
      ((∃ b', (a, b') ∈ I) → (a, b) ∈ I) := by
    intro a
    by_cases ha : a = a₀
    · exact ⟨b₀, fun _ => rfl, fun _ => ha ▸ h₀⟩
    · by_cases hex : ∃ b', (a, b') ∈ I
      · obtain ⟨b, hb⟩ := hex
        exact ⟨b, fun h => absurd h ha, fun _ => hb⟩
      · exact ⟨b₀, fun h => absurd h ha, fun h => absurd h hex⟩
  choose c hc₀ hcI using key
  refine ⟨I.filter (fun p => p.2 = c p.1), ⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
  · intro a b b' hb hb'
    simp only [Finset.mem_filter] at hb hb'
    rw [hb.2, hb'.2]
  · intro a b hab
    exact ⟨c a, Finset.mem_filter.mpr ⟨hcI a ⟨b, hab⟩, rfl⟩⟩
  · exact Finset.mem_filter.mpr ⟨h₀, (hc₀ a₀ rfl).symm⟩

theorem exists_repair (I : Finset (α × β)) : ∃ R, IsRepair I R := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨⟨a, b⟩, hab⟩
  · exact ⟨∅, Finset.Subset.refl _, consistent_empty, by simp⟩
  · obtain ⟨R, hR, -⟩ := exists_repair_containing hab
    exact ⟨R, hR⟩

/-- A consistent instance is a repair of itself. -/
theorem isRepair_self {I : Finset (α × β)} (hI : Consistent I) :
    IsRepair I I :=
  ⟨Finset.Subset.refl _, hI, fun _a b hab => ⟨b, hab⟩⟩

/-- A consistent instance has no other repair. -/
theorem eq_of_isRepair_of_consistent {I R : Finset (α × β)}
    (hI : Consistent I) (hR : IsRepair I R) : R = I := by
  apply Finset.Subset.antisymm hR.1
  intro p hp
  obtain ⟨a, b⟩ := p
  obtain ⟨b', hb'⟩ := hR.2.2 a b hp
  have : b = b' := hI a b b' hp (hR.1 hb')
  rw [this]; exact hb'

/-- On a consistent instance, certainty is truth in the instance. -/
theorem certain_iff_of_consistent {I : Finset (α × β)} (hI : Consistent I)
    (Q : Finset (α × β) → Prop) : Certain I Q ↔ Q I := by
  constructor
  · intro h; exact h I (isRepair_self hI)
  · intro h R hR; rwa [eq_of_isRepair_of_consistent hI hR]

theorem certain_mono {I : Finset (α × β)} {Q Q' : Finset (α × β) → Prop}
    (h : ∀ R, Q R → Q' R) (hQ : Certain I Q) : Certain I Q' :=
  fun R hR => h R (hQ R hR)

theorem certain_and {I : Finset (α × β)} {Q Q' : Finset (α × β) → Prop}
    (hQ : Certain I Q) (hQ' : Certain I Q') :
    Certain I (fun R => Q R ∧ Q' R) :=
  fun R hR => ⟨hQ R hR, hQ' R hR⟩

theorem possible_or {I : Finset (α × β)} {Q Q' : Finset (α × β) → Prop}
    (h : Possible I Q ∨ Possible I Q') :
    Possible I (fun R => Q R ∨ Q' R) := by
  rcases h with ⟨R, hR, hQ⟩ | ⟨R, hR, hQ⟩
  · exact ⟨R, hR, Or.inl hQ⟩
  · exact ⟨R, hR, Or.inr hQ⟩

theorem possible_of_certain {I : Finset (α × β)}
    {Q : Finset (α × β) → Prop} (h : Certain I Q) : Possible I Q := by
  obtain ⟨R, hR⟩ := exists_repair I
  exact ⟨R, hR, h R hR⟩

/-- A fact is certain iff its key group is a singleton. -/
theorem certain_fact_iff {I : Finset (α × β)} {a : α} {b : β}
    (hab : (a, b) ∈ I) :
    Certain I (fun R => (a, b) ∈ R) ↔
      ∀ b', (a, b') ∈ I → b' = b := by
  constructor
  · intro h b' hb'
    obtain ⟨R, hR, hb'R⟩ := exists_repair_containing hb'
    have hbR := h R hR
    exact hR.2.1 a b' b hb'R hbR
  · intro h R hR
    obtain ⟨b', hb'⟩ := hR.2.2 a b hab
    have : b' = b := h b' (hR.1 hb')
    rwa [this] at hb'

/-- Every fact is possible. -/
theorem possible_fact {I : Finset (α × β)} {a : α} {b : β}
    (hab : (a, b) ∈ I) : Possible I (fun R => (a, b) ∈ R) := by
  obtain ⟨R, hR, hbR⟩ := exists_repair_containing hab
  exact ⟨R, hR, hbR⟩

/-- Existential at a present key is certain. -/
theorem certain_exists_of_mem {I : Finset (α × β)} {a : α} {b : β}
    (hab : (a, b) ∈ I) :
    Certain I (fun R => ∃ b', (a, b') ∈ R) :=
  fun _R hR => hR.2.2 a b hab

/-- Self-join for two different values at one key is never possible. -/
theorem not_possible_selfjoin_neq (I : Finset (α × β)) (a : α) :
    ¬ Possible I (fun R => ∃ b b', (a, b) ∈ R ∧ (a, b') ∈ R ∧ b ≠ b') := by
  rintro ⟨R, hR, b, b', hb, hb', hne⟩
  exact hne (hR.2.1 a b b' hb hb')

/-- Certain answers only shrink when facts are added at new keys is
false in general; instead: certainty over a sub-instance with the same
keys present transfers. Here the usable direction: if every repair of
`I` is a repair of `J`, certainty over `J` implies certainty over `I`. -/
theorem certain_of_repair_subset {I J : Finset (α × β)}
    {Q : Finset (α × β) → Prop}
    (h : ∀ R, IsRepair I R → IsRepair J R) (hQ : Certain J Q) :
    Certain I Q :=
  fun R hR => hQ R (h R hR)

theorem main_subcase {I : Finset (α × β)} {a : α} {b : β}
    (hab : (a, b) ∈ I) :
    (∃ R, IsRepair I R ∧ (a, b) ∈ R) ∧
    Certain I (fun R => ∃ b', (a, b') ∈ R) ∧
    ¬ Possible I (fun R => ∃ b b', (a, b) ∈ R ∧ (a, b') ∈ R ∧ b ≠ b') ∧
    (Certain I (fun R => (a, b) ∈ R) ↔ ∀ b', (a, b') ∈ I → b' = b) :=
  ⟨exists_repair_containing hab, certain_exists_of_mem hab,
   not_possible_selfjoin_neq I a, certain_fact_iff hab⟩

end Cqa

#print axioms Cqa.exists_repair_containing
#print axioms Cqa.exists_repair
#print axioms Cqa.eq_of_isRepair_of_consistent
#print axioms Cqa.certain_iff_of_consistent
#print axioms Cqa.certain_and
#print axioms Cqa.possible_of_certain
#print axioms Cqa.certain_fact_iff
#print axioms Cqa.not_possible_selfjoin_neq
#print axioms Cqa.main_subcase
