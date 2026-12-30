import Mathlib.Tactic

/-!
# g-conforti-cornuejols — subcases (explicitly non-progress)

Stated problem (title): Conforti–Cornuéjols conjecture.
Catalogue known: verified up to 10 ground elements
(Abdi–Schwarcz v2).  Own explicit definitions below; not claimed
as a proof of the posed target.  No max-flow/min-cut (Mengerian)
property, blocking-clutter theorem, or counterexample is
formalised; only elementary shadows: clutters as antichains,
hitting sets (transversals), minimal hitting sets (blocker
members), packings of pairwise disjoint members, the packing
bound `ν ≤ τ` and its weighted form, existence of a blocker
member inside any hitting set, the double-blocker inclusion
shadow (every member meets every blocker member), and the
triangle-edge clutter, which is its own blocker and has packing
number `1` but transversal number `2`.
-/

namespace ConfortiCornuejols

variable {α : Type*} [DecidableEq α]

/-- A clutter, in our explicit sense: an antichain of finite sets. -/
def IsClutter (C : Finset (Finset α)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ⊆ B → A = B

/-- `T` hits (is a transversal of) every member of `C`. -/
def Hits (C : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ A ∈ C, (A ∩ T).Nonempty

/-- A blocker member: a minimal hitting set. -/
def IsBlockerMember (C : Finset (Finset α)) (B : Finset α) : Prop :=
  Hits C B ∧ ∀ x ∈ B, ¬ Hits C (B.erase x)

/-- A packing: pairwise disjoint members of `C`. -/
def IsPacking (C P : Finset (Finset α)) : Prop :=
  P ⊆ C ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

instance (C : Finset (Finset α)) : Decidable (IsClutter C) := by
  unfold IsClutter; infer_instance

instance (C : Finset (Finset α)) (T : Finset α) : Decidable (Hits C T) := by
  unfold Hits; infer_instance

instance (C : Finset (Finset α)) (B : Finset α) :
    Decidable (IsBlockerMember C B) := by
  unfold IsBlockerMember; infer_instance

instance (C P : Finset (Finset α)) : Decidable (IsPacking C P) := by
  unfold IsPacking; infer_instance

omit [DecidableEq α] in
theorem not_ssubset_of_isClutter {C : Finset (Finset α)} (hC : IsClutter C)
    {A B : Finset α} (hA : A ∈ C) (hB : B ∈ C) : ¬ A ⊂ B := by
  intro h
  exact h.ne (hC A hA B hB h.subset)

theorem hits_mono {C : Finset (Finset α)} {T U : Finset α}
    (h : Hits C T) (hTU : T ⊆ U) : Hits C U := by
  intro A hA
  obtain ⟨x, hx⟩ := h A hA
  exact ⟨x, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hx).1, hTU (Finset.mem_inter.mp hx).2⟩⟩

theorem hits_univ [Fintype α] {C : Finset (Finset α)}
    (h : ∀ A ∈ C, A.Nonempty) : Hits C Finset.univ := by
  intro A hA
  obtain ⟨x, hx⟩ := h A hA
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_univ x⟩⟩

/-- Double-blocker shadow: every member meets every blocker member. -/
theorem inter_nonempty_of_mem_of_blocker {C : Finset (Finset α)}
    {A B : Finset α} (hA : A ∈ C) (hB : IsBlockerMember C B) :
    (A ∩ B).Nonempty :=
  hB.1 A hA

/-- Every hitting set contains a blocker member. -/
theorem exists_blocker_subset {C : Finset (Finset α)} {T : Finset α}
    (hT : Hits C T) : ∃ B ⊆ T, IsBlockerMember C B := by
  classical
  set S := T.powerset.filter (Hits C) with hS
  have hne : S.Nonempty := ⟨T, by
    simp [hS, hT]⟩
  obtain ⟨B, hB, hmin⟩ := S.exists_min_image Finset.card hne
  have hBsub : B ⊆ T := by
    have := (Finset.mem_filter.mp hB).1
    exact Finset.mem_powerset.mp this
  have hBhits : Hits C B := (Finset.mem_filter.mp hB).2
  refine ⟨B, hBsub, hBhits, ?_⟩
  intro x hx hhit
  have herase_mem : B.erase x ∈ S := by
    rw [hS]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.erase_subset x B) hBsub), hhit⟩
  have hle := hmin (B.erase x) herase_mem
  rw [Finset.card_erase_of_mem hx] at hle
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- The basic packing bound: `ν ≤ τ`. -/
theorem packing_card_le_hits_card {C P : Finset (Finset α)} {T : Finset α}
    (hP : IsPacking C P) (hT : Hits C T) : P.card ≤ T.card := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x0, _hx0⟩
  · have hPempty : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨x, hx⟩ := hT A (hP.1 hA)
      exact absurd (Finset.mem_inter.mp hx).2 (Finset.notMem_empty x)
    simp [hPempty]
  have hex : ∀ A, ∃ x, A ∈ P → x ∈ A ∧ x ∈ T := by
    intro A
    by_cases hA : A ∈ P
    · obtain ⟨x, hx⟩ := hT A (hP.1 hA)
      exact ⟨x, fun _ =>
        ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
    · exact ⟨x0, fun h => absurd h hA⟩
  choose f hf using hex
  have hfA : ∀ A ∈ P, f A ∈ A := fun A hA => (hf A hA).1
  have hfT : ∀ A ∈ P, f A ∈ T := fun A hA => (hf A hA).2
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    exact hfT A hA
  · intro A hA B hB hab
    by_contra hne
    have hdis := hP.2 A hA B hB hne
    have hmem : f A ∈ A ∩ B :=
      Finset.mem_inter.mpr ⟨hfA A hA, hab ▸ hfA B hB⟩
    rw [Finset.disjoint_iff_inter_eq_empty] at hdis
    rw [hdis] at hmem
    exact absurd hmem (Finset.notMem_empty _)

theorem packing_card_le_blocker_card {C P : Finset (Finset α)}
    {B : Finset α} (hP : IsPacking C P) (hB : IsBlockerMember C B) :
    P.card ≤ B.card :=
  packing_card_le_hits_card hP hB.1

/-- Weighted packing bound: if every member has weight at least
one, a packing has at most the total weight many members. -/
theorem packing_card_le_sum_weight [Fintype α]
    {C P : Finset (Finset α)} (hP : IsPacking C P) (w : α → ℕ)
    (hw : ∀ A ∈ C, 1 ≤ ∑ x ∈ A, w x) :
    P.card ≤ ∑ x, w x := by
  calc P.card = ∑ _A ∈ P, 1 := by simp
    _ ≤ ∑ A ∈ P, ∑ x ∈ A, w x :=
        Finset.sum_le_sum fun A hA => hw A (hP.1 hA)
    _ = ∑ x ∈ P.biUnion id, w x :=
        (Finset.sum_biUnion (fun A hA B hB hne =>
          hP.2 A hA B hB hne)).symm
    _ ≤ ∑ x, w x :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- The triangle-edge clutter on three points. -/
def triangle : Finset (Finset (Fin 3)) :=
  {{0, 1}, {1, 2}, {0, 2}}

theorem triangle_isClutter : IsClutter triangle := by
  decide

/-- The triangle clutter is its own blocker. -/
theorem triangle_blocker_iff (B : Finset (Fin 3)) :
    IsBlockerMember triangle B ↔ B ∈ triangle := by
  revert B
  decide +kernel

/-- Triangle packing number shadow: disjoint edges number at most one. -/
theorem triangle_packing_card_le_one (P : Finset (Finset (Fin 3)))
    (hP : IsPacking triangle P) : P.card ≤ 1 := by
  revert P hP
  decide +kernel

theorem triangle_hits_card_ge_two {T : Finset (Fin 3)}
    (hT : Hits triangle T) : 2 ≤ T.card := by
  revert T hT
  decide +kernel

theorem triangle_hits_example : Hits triangle {0, 1} := by
  decide

/-- Square-cycle shadow: packing and transversal both attain two. -/
def square : Finset (Finset (Fin 4)) :=
  {{0, 1}, {1, 2}, {2, 3}, {3, 0}}

theorem square_packing : IsPacking square {{0, 1}, {2, 3}} := by
  decide

theorem square_hits : Hits square {0, 2} := by
  decide

theorem main_subcase :
    (∀ (C P : Finset (Finset (Fin 3))) (T : Finset (Fin 3)),
      IsPacking C P → Hits C T → P.card ≤ T.card) ∧
    (∀ B : Finset (Fin 3), IsBlockerMember triangle B ↔ B ∈ triangle) ∧
    (2 ≤ ({0, 1} : Finset (Fin 3)).card) :=
  ⟨fun _C _P _T hP hT => packing_card_le_hits_card hP hT,
   triangle_blocker_iff, by decide⟩

#print axioms not_ssubset_of_isClutter
#print axioms hits_mono
#print axioms exists_blocker_subset
#print axioms packing_card_le_hits_card
#print axioms packing_card_le_sum_weight
#print axioms triangle_blocker_iff
#print axioms triangle_hits_card_ge_two
#print axioms square_packing
#print axioms triangle_packing_card_le_one
#print axioms square_hits
#print axioms main_subcase

end ConfortiCornuejols
