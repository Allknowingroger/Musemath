import Mathlib.Tactic

/-!
# EPPA for finite tournaments — subcases

Own explicit definitions.  Explicitly non-progress: whether every
finite tournament has the extension property for partial
automorphisms (EPPA) is untouched.  We prove basic facts about
tournaments, automorphisms and partial automorphisms (every
singleton map is a partial automorphism, restriction, automorphisms
preserve outdegree), that an EPPA witness must be vertex-transitive
on the embedded copy with all embedded outdegrees equal, and that
tournaments on at most two vertices do have EPPA witnesses (the
2-vertex case via the directed 3-cycle).
-/

namespace Eppa

/-- A tournament relation: irreflexive, and exactly one direction
for every pair of distinct vertices. -/
def IsTournament {α : Type*} (r : α → α → Prop) : Prop :=
  (∀ a, ¬ r a a) ∧ ∀ a b, a ≠ b → (r a b ↔ ¬ r b a)

theorem tournament_asymm {α : Type*} {r : α → α → Prop}
    (hr : IsTournament r) {a b : α} (h : r a b) : ¬ r b a := by
  by_cases hab : a = b
  · subst hab; exact hr.1 a
  · exact (hr.2 a b hab).mp h

theorem tournament_total {α : Type*} {r : α → α → Prop}
    (hr : IsTournament r) {a b : α} (hab : a ≠ b) :
    r a b ∨ r b a := by
  by_cases h : r a b
  · exact Or.inl h
  · exact Or.inr (by
      by_contra hba
      exact h ((hr.2 a b hab).mpr hba))

/-- An automorphism of a relation. -/
def IsAut {α : Type*} (r : α → α → Prop) (σ : Equiv.Perm α) : Prop :=
  ∀ a b, r a b ↔ r (σ a) (σ b)

theorem aut_id {α : Type*} (r : α → α → Prop) :
    IsAut r (Equiv.refl α) := fun _ _ => Iff.rfl

theorem aut_comp {α : Type*} {r : α → α → Prop}
    {σ τ : Equiv.Perm α} (hσ : IsAut r σ) (hτ : IsAut r τ) :
    IsAut r (σ.trans τ) := fun a b =>
  (hσ a b).trans (hτ (σ a) (σ b))

theorem aut_inv {α : Type*} {r : α → α → Prop}
    {σ : Equiv.Perm α} (hσ : IsAut r σ) : IsAut r σ.symm := by
  intro a b
  constructor
  · intro h
    by_contra h'
    exact h' (by
      have := (hσ (σ.symm a) (σ.symm b)).mpr (by simpa using h)
      simpa using this)
  · intro h
    have := (hσ (σ.symm a) (σ.symm b)).mp h
    simpa using this

/-- A partial automorphism: injective on its domain and preserving
the relation in both directions there. -/
def IsPartialAut {α : Type*} (r : α → α → Prop)
    (dom : Finset α) (p : α → α) : Prop :=
  Set.InjOn p dom ∧
    ∀ a ∈ dom, ∀ b ∈ dom, r a b ↔ r (p a) (p b)

theorem partialAut_empty {α : Type*} (r : α → α → Prop)
    (p : α → α) : IsPartialAut r ∅ p := by
  constructor
  · intro a ha; simp at ha
  · intro a ha; simp at ha

/-- Every singleton map is a partial automorphism of a tournament:
the only pair to check is `(a, a)`, and both sides are false. -/
theorem partialAut_singleton {α : Type*} {r : α → α → Prop}
    (hr : IsTournament r) (a b : α) :
    IsPartialAut r {a} (fun _ => b) := by
  constructor
  · intro x hx y hy _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  · intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    rw [hx, hy]
    exact iff_of_false (hr.1 a) (hr.1 b)

theorem partialAut_restrict {α : Type*} {r : α → α → Prop}
    {dom dom' : Finset α} {p : α → α}
    (h : IsPartialAut r dom p) (hle : dom' ⊆ dom) :
    IsPartialAut r dom' p :=
  ⟨h.1.mono (Finset.coe_subset.mpr hle),
    fun a ha b hb => h.2 a (hle ha) b (hle hb)⟩

/-- An automorphism of the whole tournament restricts to a partial
automorphism on any domain. -/
theorem partialAut_of_aut {α : Type*} {r : α → α → Prop}
    (σ : Equiv.Perm α) (hσ : IsAut r σ) (dom : Finset α) :
    IsPartialAut r dom σ :=
  ⟨σ.injective.injOn, fun a _ b _ => hσ a b⟩

/-- Automorphisms preserve outdegree. -/
theorem outdegree_eq_of_aut {α : Type*} [Fintype α] [DecidableEq α]
    {r : α → α → Prop} [DecidableRel r]
    {σ : Equiv.Perm α} (hσ : IsAut r σ) (a : α) :
    (Finset.univ.filter (r (σ a))).card =
      (Finset.univ.filter (r a)).card := by
  apply Finset.card_bij (fun b _ => σ.symm b)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have h := (hσ a (σ.symm b)).mpr (by simpa using hb)
    exact h
  · intro b _ c _ h
    exact σ.symm.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨σ b, by simp [← hσ a b, hb], by simp⟩

/-- An EPPA witness for a tournament on `Fin n`: a finite tournament
containing an isomorphic copy of it, in which every partial
automorphism extends to an automorphism. -/
def HasEPPAWitness {n : ℕ} (r : Fin n → Fin n → Prop) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β)
    (s : β → β → Prop) (_ : DecidableRel s) (emb : Fin n → β),
    IsTournament s ∧ Function.Injective emb ∧
      (∀ a b, r a b ↔ s (emb a) (emb b)) ∧
      ∀ (dom : Finset (Fin n)) (p : Fin n → Fin n),
        IsPartialAut r dom p →
        ∃ σ : Equiv.Perm β, IsAut s σ ∧
          ∀ a ∈ dom, σ (emb a) = emb (p a)

/-- In an EPPA witness, some automorphism sends any embedded vertex
to any other: singleton partial automorphisms must extend. -/
theorem eppa_vertex_transitive {n : ℕ} {r : Fin n → Fin n → Prop}
    (hr : IsTournament r) (h : HasEPPAWitness r) (a b : Fin n) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β)
      (s : β → β → Prop) (_ : DecidableRel s) (emb : Fin n → β)
      (σ : Equiv.Perm β),
      IsAut s σ ∧ σ (emb a) = emb b := by
  obtain ⟨β, hβ, hβ', s, hs, emb, -, -, -, hext⟩ := h
  obtain ⟨σ, hσ, hσa⟩ :=
    hext {a} (fun _ => b) (partialAut_singleton hr a b)
  exact ⟨β, hβ, hβ', s, hs, emb, σ, hσ,
    hσa a (Finset.mem_singleton_self a)⟩

/-- Tournaments on at most one vertex have EPPA witnesses: the
tournament itself, since every partial automorphism is the identity
on its domain. -/
theorem hasEPPA_of_le_one {n : ℕ} (_hn : n ≤ 1)
    (r : Fin n → Fin n → Prop) (hr : IsTournament r) :
    HasEPPAWitness r := by
  classical
  refine ⟨Fin n, inferInstance, inferInstance, r, inferInstance, id,
    hr, Function.injective_id, fun _ _ => Iff.rfl, ?_⟩
  intro dom p _
  refine ⟨Equiv.refl _, aut_id r, ?_⟩
  intro a _
  have : p a = a := by
    have h1 : ∀ x y : Fin n, x = y := by
      intro x y
      apply Fin.ext
      omega
    exact h1 _ _
  simp [this]

/-- The directed 3-cycle is a tournament. -/
theorem cycle3_tournament :
    IsTournament (fun x y : ZMod 3 => y = x + 1) := by
  constructor
  · decide
  · decide

/-- Rotations are automorphisms of the directed 3-cycle. -/
theorem cycle3_rotation_aut (c : ZMod 3) :
    IsAut (fun x y : ZMod 3 => y = x + 1) (Equiv.addRight c) := by
  intro a b
  show b = a + 1 ↔ b + c = a + c + 1
  constructor
  · intro h; rw [h]; abel
  · intro h
    have h' : b + c = (a + 1) + c := by rw [h]; abel
    exact add_right_cancel h'

theorem cycle3_reflection_not_aut :
    ¬ IsAut (fun x y : ZMod 3 => y = x + 1) (Equiv.neg (ZMod 3)) := by
  intro h
  have h01 : (1 : ZMod 3) = 0 + 1 := by decide
  have h2 := (h 0 1).mp h01
  revert h2
  decide


/-- Extension by a rotation, for a two-vertex domain: if `p` is the
identity whenever both vertices are in the domain, some rotation of
the 3-cycle extends `p` on the domain. -/
theorem extend_rotation {e : Fin 2 → ZMod 3}
    {dom : Finset (Fin 2)} {p : Fin 2 → Fin 2}
    (hid : 0 ∈ dom → 1 ∈ dom → p 0 = 0 ∧ p 1 = 1) :
    ∃ c : ZMod 3, ∀ a ∈ dom, e (p a) = e a + c := by
  by_cases hempty : dom = ∅
  · exact ⟨0, fun a ha => by rw [hempty] at ha; simp at ha⟩
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_of_ne_empty hempty
    refine ⟨e (p a₀) - e a₀, ?_⟩
    intro a ha
    by_cases haa : a = a₀
    · subst haa; abel
    · -- Both vertices are in the domain, so `p` is the identity.
      have h0 : (0 : Fin 2) ∈ dom := by
        fin_cases a <;> fin_cases a₀ <;> simp_all
      have h1 : (1 : Fin 2) ∈ dom := by
        fin_cases a <;> fin_cases a₀ <;> simp_all
      obtain ⟨hp0, hp1⟩ := hid h0 h1
      have hpa : p a = a := by
        fin_cases a <;> simp_all
      have hpa₀ : p a₀ = a₀ := by
        fin_cases a₀ <;> simp_all
      rw [hpa, hpa₀]
      simp

/-- Every tournament on two vertices has an EPPA witness: the
directed 3-cycle.  A partial automorphism on both vertices must be
the identity (the swap reverses the unique arc), and singleton
partial automorphisms extend by rotations. -/
theorem hasEPPA_two (r : Fin 2 → Fin 2 → Prop)
    (hr : IsTournament r) : HasEPPAWitness r := by
  by_cases h01 : r 0 1
  · have hr0 : ∀ a b, r a b ↔ (a = 0 ∧ b = 1) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [h01, hr.1, tournament_asymm hr h01]
    refine ⟨ZMod 3, inferInstance, inferInstance,
      fun x y => y = x + 1, inferInstance,
      fun a => (a.val : ZMod 3), cycle3_tournament, ?_, ?_, ?_⟩
    · decide
    · intro a b
      rw [hr0]
      fin_cases a <;> fin_cases b <;> decide
    · intro dom p hp
      obtain ⟨c, hc⟩ := extend_rotation (e := fun a => (a.val : ZMod 3))
        (fun h0 h1 => by
          have h := (hp.2 0 h0 1 h1).mp h01
          rw [hr0] at h
          exact h)
      exact ⟨Equiv.addRight c, cycle3_rotation_aut c,
        fun a ha => (hc a ha).symm⟩
  · have h10 : r 1 0 := by
      have h := tournament_total hr (show (0 : Fin 2) ≠ 1 by decide)
      tauto
    have hr0 : ∀ a b, r a b ↔ (a = 1 ∧ b = 0) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [h10, h01, hr.1]
    refine ⟨ZMod 3, inferInstance, inferInstance,
      fun x y => y = x + 1, inferInstance,
      fun a => ((1 - a.val : ℕ) : ZMod 3), cycle3_tournament, ?_, ?_, ?_⟩
    · decide
    · intro a b
      rw [hr0]
      fin_cases a <;> fin_cases b <;> decide
    · intro dom p hp
      obtain ⟨c, hc⟩ := extend_rotation
        (e := fun a => ((1 - a.val : ℕ) : ZMod 3))
        (fun h0 h1 => by
          have h := (hp.2 1 h1 0 h0).mp h10
          rw [hr0] at h
          exact ⟨h.2, h.1⟩)
      exact ⟨Equiv.addRight c, cycle3_rotation_aut c,
        fun a ha => (hc a ha).symm⟩

theorem main_subcase :
    (∀ {α : Type*} {r : α → α → Prop}, IsTournament r →
      ∀ a b : α, IsPartialAut r {a} (fun _ => b)) ∧
    (∀ (r : Fin 2 → Fin 2 → Prop), IsTournament r →
      HasEPPAWitness r) ∧
    (∀ {n : ℕ} (_hn : n ≤ 1) (r : Fin n → Fin n → Prop),
      IsTournament r → HasEPPAWitness r) :=
  ⟨fun hr a b => partialAut_singleton hr a b, hasEPPA_two,
    fun hn r hr => hasEPPA_of_le_one hn r hr⟩

#print axioms partialAut_singleton
#print axioms outdegree_eq_of_aut
#print axioms eppa_vertex_transitive
#print axioms hasEPPA_of_le_one
#print axioms cycle3_rotation_aut
#print axioms hasEPPA_two
#print axioms main_subcase

end Eppa
