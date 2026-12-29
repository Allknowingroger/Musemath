import Mathlib.Tactic

/-!
# binary-q-fano-plane — subcases (explicitly non-progress)

Stated problem: is there a family of 3-dimensional subspaces of
`𝔽₂⁷` such that every 2-dimensional subspace is contained in
exactly one member?  Such a family would have 381 members
(`A₂(7,4;3) = 381`); the largest known packing has 333 members
and existence is open.  This file uses its own explicit abstract
definitions below (a member is represented by the set of its
seven 2-dimensional subspaces, or by its seven nonzero vectors)
and is **not** claimed as a proof of the posed target: existence
and non-existence are both untouched.

Genuine attempt (double thinking time): enumeration of all
11,811 3-subspaces and 2,667 2-subspaces of `𝔽₂⁷`, randomised
and minimum-blocking greedy packings, a Singer-cycle orbit
analysis (21 line-orbits; no three member-orbits partition
them), annealed exact-cover local search at sizes 280–333, and
a time-limited MILP packing formulation.  No design and no
packing near the known 333 was found.  Details are in the
folder README.

Proved subcases, explicitly non-progress:

* `seven_mul_card_le`: pairwise disjoint 7-sets number at most
  a seventh of the ambient set (the counting bound);
* `card_le_381`: at most 381 members (2,667 lines, 7 per member);
* `existsUnique_of_card_eq_381`: a 381-member packing is an
  exact cover — every line lies in a unique member;
* `point_degree_eq_21`: in a 381-member family of 7-point sets
  on 127 points with uniform point degree `r`, necessarily
  `r = 21`;
* `card_le_381_of_inter_le_one`: the pair-counting bound —
  7-point sets on 127 points pairwise meeting in at most one
  point number at most 381;
* `fano_example`: the classical Fano plane `S(2,3,7)`, the
  one-dimension-down analogue, exists explicitly.
-/

namespace QFanoSubcases

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Counting bound: pairwise disjoint 7-element subsets of a
finite type number at most a seventh of the ambient cardinality.
Applied with `α` the 2,667 two-dimensional subspaces of `𝔽₂⁷`
and each member contributing its seven 2-subspaces. -/
theorem seven_mul_card_le (F : Finset (Finset α))
    (hcard : ∀ A ∈ F, A.card = 7)
    (hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    7 * F.card ≤ Fintype.card α := by
  have h1 : (F.biUnion id).card = ∑ A ∈ F, A.card :=
    Finset.card_biUnion hdisj
  have h2 : ∑ A ∈ F, A.card = 7 * F.card := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h3 : (F.biUnion id).card ≤ Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- At most 381 members: 2,667 lines, seven per member. -/
theorem card_le_381 (F : Finset (Finset α))
    (hα : Fintype.card α = 2667)
    (hcard : ∀ A ∈ F, A.card = 7)
    (hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    F.card ≤ 381 := by
  have h := seven_mul_card_le F hcard hdisj
  omega

/-- A packing attaining 381 is an exact cover: every line lies
in a unique member. -/
theorem existsUnique_of_card_eq_381 (F : Finset (Finset α))
    (hα : Fintype.card α = 2667)
    (hcard : ∀ A ∈ F, A.card = 7)
    (hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (hF : F.card = 381) (l : α) :
    ∃! A, A ∈ F ∧ l ∈ A := by
  have h1 : (F.biUnion id).card = ∑ A ∈ F, A.card :=
    Finset.card_biUnion hdisj
  have h2 : ∑ A ∈ F, A.card = 2667 := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, hF]
  have hunion : F.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [h1, h2, hα]
  have hl : l ∈ F.biUnion id := by rw [hunion]; exact Finset.mem_univ l
  rw [Finset.mem_biUnion] at hl
  obtain ⟨A, hAF, hlA⟩ := hl
  refine ⟨A, ⟨hAF, by simpa using hlA⟩, ?_⟩
  rintro B ⟨hBF, hlB⟩
  by_contra hne
  have hd := hdisj B hBF A hAF hne
  exact Finset.disjoint_left.mp hd hlB (by simpa using hlA)

/-- Point degree in a putative design: 381 members of 7 points
on 127 points, every point in exactly `r` members, forces
`r = 21` (since `381 * 7 = 127 * 21`). -/
theorem point_degree_eq_21 (F : Finset (Finset α))
    (hα : Fintype.card α = 127)
    (hcard : ∀ A ∈ F, A.card = 7)
    (hF : F.card = 381) (r : ℕ)
    (hr : ∀ x : α, (F.filter (fun A => x ∈ A)).card = r) :
    r = 21 := by
  have hsum : ∑ x : α, (F.filter (fun A => x ∈ A)).card
      = ∑ A ∈ F, A.card := by
    have step1 : ∀ x : α, (F.filter (fun A => x ∈ A)).card
        = ∑ A ∈ F, (if x ∈ A then 1 else 0) := fun x =>
      Finset.card_filter _ _
    rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro A _
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp
  have hleft : ∑ x : α, (F.filter (fun A => x ∈ A)).card
      = 127 * r := by
    rw [Finset.sum_congr rfl (fun x _ => hr x), Finset.sum_const,
      Finset.card_univ, hα, smul_eq_mul]
  have hright : ∑ A ∈ F, A.card = 381 * 7 := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, hF]
  omega

/-- Pair-counting bound: 7-point sets on 127 points, pairwise
meeting in at most one point (as distinct members of a
q-Fano packing do, since two common nonzero vectors would span
a common 2-subspace), number at most 381. -/
theorem card_le_381_of_inter_le_one (F : Finset (Finset α))
    (hα : Fintype.card α = 127)
    (hcard : ∀ A ∈ F, A.card = 7)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) :
    F.card ≤ 381 := by
  have hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
      Disjoint (A.powersetCard 2) (B.powersetCard 2) := by
    intro A hAF B hBF hne
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rw [Finset.mem_powersetCard] at hpA hpB
    have hsub : p ⊆ A ∩ B := Finset.subset_inter hpA.1 hpB.1
    have := Finset.card_le_card hsub
    have := hinter A hAF B hBF hne
    omega
  have h1 : (F.biUnion (fun A => A.powersetCard 2)).card
      = ∑ A ∈ F, (A.powersetCard 2).card :=
    Finset.card_biUnion hdisj
  have h2 : ∑ A ∈ F, (A.powersetCard 2).card = 21 * F.card := by
    have : ∀ A ∈ F, (A.powersetCard 2).card = 21 := by
      intro A hAF
      rw [Finset.card_powersetCard, hcard A hAF]
      decide
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h3 : (F.biUnion (fun A => A.powersetCard 2)).card
      ≤ ((Finset.univ : Finset α).powersetCard 2).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨A, _, hpA⟩ := hp
    rw [Finset.mem_powersetCard] at hpA ⊢
    exact ⟨Finset.subset_univ p, hpA.2⟩
  have h4 : ((Finset.univ : Finset α).powersetCard 2).card = 8001 := by
    rw [Finset.card_powersetCard, Finset.card_univ, hα]
    decide
  omega

/-- The classical Fano plane: seven triples on seven points,
every pair of distinct points in a unique triple.  This is the
analogue one dimension down (`S(2,3,7)`); the `𝔽₂⁷` case above
is open. -/
def fanoFamily : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6},
   {2, 3, 6}, {2, 4, 5}}

theorem fano_example :
    fanoFamily.card = 7 ∧
    (∀ A ∈ fanoFamily, A.card = 3) ∧
    ∀ x y : Fin 7, x ≠ y →
      (fanoFamily.filter (fun A => x ∈ A ∧ y ∈ A)).card = 1 := by
  decide +kernel

/-- Combined form of the counting subcases. -/
theorem main_subcase (F : Finset (Finset α))
    (hα : Fintype.card α = 2667)
    (hcard : ∀ A ∈ F, A.card = 7)
    (hdisj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    F.card ≤ 381 ∧
    (F.card = 381 → ∀ l : α, ∃! A, A ∈ F ∧ l ∈ A) := by
  refine ⟨card_le_381 F hα hcard hdisj, fun hF l => ?_⟩
  exact existsUnique_of_card_eq_381 F hα hcard hdisj hF l

#print axioms seven_mul_card_le
#print axioms card_le_381
#print axioms existsUnique_of_card_eq_381
#print axioms point_degree_eq_21
#print axioms card_le_381_of_inter_le_one
#print axioms fano_example
#print axioms main_subcase

end QFanoSubcases
