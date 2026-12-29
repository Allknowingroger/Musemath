import Mathlib.Tactic

/-!
# efx-existence-additive — subcases (explicitly non-progress)

Stated problem: `n ≥ 1` agents share `m` indivisible goods with
additive nonnegative valuations; does a complete EFX allocation
(envy-free up to any good) always exist?  Known for `n ≤ 3`,
for `m ≤ n + 3`, and for 4 agents with `m ≤ 10`; open for every
`n ≥ 4` in general.  This file uses its own explicit definitions
below (an allocation is a function assigning each good to an
agent; bundle values are sums over the assigned goods).  It is
**not** claimed as a proof of the posed target: existence in
general is untouched.

Genuine attempt (double thinking time): exact enumeration of all
allocations in C (`efx49_search.c`) counting EFX allocations and
the minimum maximum violation, over random and structured
valuation families at the smallest open sizes (`n = 4, m = 11`
and `n = 5, m = 9`), plus hill-climbing on the violation
objective.  Every instance tested had many EFX allocations; no
counterexample and no general construction was found.  Details
are in the folder README.

Proved subcases, explicitly non-progress:

* `efx_of_envyFree`: an envy-free allocation is EFX;
* `ef1_of_efx`: an EFX allocation is EF1;
* `exists_efx_of_goods_le_agents`: if `m ≤ n` an EFX allocation
  exists (give each good to a distinct agent; every bundle has
  at most one good, so removing any positively valued good from
  another bundle leaves it empty);
* `exists_efx_of_disjoint_supports`: if every good is valued
  positively by at most one agent, an EFX allocation exists
  (give each good to an agent who values it, if any; then no
  agent values another's bundle at all);
* `exists_efx_one_agent`: the one-agent case.
-/

namespace EfxSubcases

variable {n m : ℕ} (v : Fin n → Fin m → ℚ)

/-- The bundle of goods assigned to agent `j`. -/
def bundle (A : Fin m → Fin n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => A g = j)

/-- Agent `i`'s additive value for a set of goods. -/
def val (i : Fin n) (S : Finset (Fin m)) : ℚ :=
  ∑ g ∈ S, v i g

/-- EFX: removing any positively valued good from another
agent's bundle kills `i`'s envy of that bundle. -/
def EFX (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g ∈ bundle A j, 0 < v i g →
    val v i (bundle A j \ {g}) ≤ val v i (bundle A i)

/-- EF1: removing some good from another agent's bundle kills
`i`'s envy of that bundle. -/
def EF1 (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    bundle A j = ∅ ∨ ∃ g ∈ bundle A j,
      val v i (bundle A j \ {g}) ≤ val v i (bundle A i)

/-- Envy-freeness. -/
def EnvyFree (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, val v i (bundle A j) ≤ val v i (bundle A i)

theorem val_nonneg (hv : ∀ i g, 0 ≤ v i g) (i : Fin n)
    (S : Finset (Fin m)) : 0 ≤ val v i S :=
  Finset.sum_nonneg fun g _ => hv i g

theorem val_le_of_subset (hv : ∀ i g, 0 ≤ v i g) (i : Fin n)
    {S T : Finset (Fin m)} (h : S ⊆ T) : val v i S ≤ val v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv i g

/-- An envy-free allocation is EFX. -/
theorem efx_of_envyFree (hv : ∀ i g, 0 ≤ v i g) {A : Fin m → Fin n}
    (h : EnvyFree v A) : EFX v A := by
  intro i j _ g _ _
  exact le_trans
    (val_le_of_subset v hv i Finset.sdiff_subset) (h i j)

/-- An EFX allocation is EF1. -/
theorem ef1_of_efx (hv : ∀ i g, 0 ≤ v i g) {A : Fin m → Fin n}
    (h : EFX v A) : EF1 v A := by
  intro i j hij
  by_cases hbj : bundle A j = ∅
  · exact Or.inl hbj
  · right
    by_cases hpos : ∃ g ∈ bundle A j, 0 < v i g
    · obtain ⟨g, hg, hgp⟩ := hpos
      exact ⟨g, hg, h i j hij g hg hgp⟩
    · push Not at hpos
      obtain ⟨g, hg⟩ := Finset.nonempty_of_ne_empty hbj
      refine ⟨g, hg, le_trans ?_ (val_nonneg v hv i _)⟩
      have : val v i (bundle A j \ {g}) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        exact le_antisymm (hpos x (Finset.mem_sdiff.mp hx).1) (hv i x)
      rw [this]

/-- If every bundle has at most one good, the allocation is EFX:
removing a good from another bundle leaves it empty. -/
theorem efx_of_bundle_card_le_one (hv : ∀ i g, 0 ≤ v i g)
    {A : Fin m → Fin n}
    (hcard : ∀ j, (bundle A j).card ≤ 1) : EFX v A := by
  intro i j _ g hg _
  have hempty : bundle A j \ {g} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxj : x ∈ bundle A j := (Finset.mem_sdiff.mp hx).1
    have hxg : x ≠ g := by
      have := Finset.mem_sdiff.mp hx
      simpa using this.2
    have h2 : ({g, x} : Finset (Fin m)) ⊆ bundle A j := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hg
      · exact hxj
    have := Finset.card_le_card h2
    rw [Finset.card_pair (Ne.symm hxg)] at this
    have hj := hcard j
    omega
  rw [hempty]
  simp only [val, Finset.sum_empty]
  exact val_nonneg v hv i _

/-- If there are at most as many goods as agents, an EFX
allocation exists: assign distinct agents to distinct goods. -/
theorem exists_efx_of_goods_le_agents (hv : ∀ i g, 0 ≤ v i g)
    (hmn : m ≤ n) : ∃ A : Fin m → Fin n, EFX v A := by
  refine ⟨fun g => Fin.castLE hmn g, efx_of_bundle_card_le_one v hv ?_⟩
  intro j
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have : (x : ℕ) = (y : ℕ) := by
    have h1 : (Fin.castLE hmn x : ℕ) = (j : ℕ) := by rw [hx]
    have h2 : (Fin.castLE hmn y : ℕ) = (j : ℕ) := by rw [hy]
    simpa using h1.trans h2.symm
  exact Fin.ext this

/-- If every good is valued positively by at most one agent, an
EFX allocation exists: give each good to an agent who values it
positively when there is one.  Then every agent values every
other bundle at zero. -/
theorem exists_efx_of_disjoint_supports (_hv : ∀ i g, 0 ≤ v i g)
    (hn : 0 < n)
    (hdisj : ∀ g i j, 0 < v i g → 0 < v j g → i = j) :
    ∃ A : Fin m → Fin n, EFX v A := by
  classical
  let A : Fin m → Fin n := fun g =>
    if h : ∃ i, 0 < v i g then h.choose else ⟨0, hn⟩
  refine ⟨A, fun i j hij g hg hgp => ?_⟩
  have hAj : A g = j := by
    simpa [bundle] using hg
  have hex : ∃ i, 0 < v i g := ⟨i, hgp⟩
  have hchoose : 0 < v (hex.choose) g := hex.choose_spec
  have hA : A g = hex.choose := dif_pos hex
  have hjeq : hex.choose = j := by rw [← hA, hAj]
  have hchoose' : 0 < v j g := hjeq ▸ hchoose
  have : i = j := hdisj g i j hgp hchoose'
  exact absurd this hij

/-- The one-agent case. -/
theorem exists_efx_one_agent (w : Fin 1 → Fin m → ℚ)
    (_hw : ∀ i g, 0 ≤ w i g) :
    ∃ A : Fin m → Fin 1, EFX w A := by
  refine ⟨fun _ => 0, fun i j hij => ?_⟩
  exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij

/-- Combined form of the subcases above. -/
theorem main_subcase (hv : ∀ i g, 0 ≤ v i g) :
    (∀ A : Fin m → Fin n, EnvyFree v A → EFX v A) ∧
    (∀ A : Fin m → Fin n, EFX v A → EF1 v A) ∧
    (m ≤ n → ∃ A : Fin m → Fin n, EFX v A) ∧
    (0 < n → (∀ g i j, 0 < v i g → 0 < v j g → i = j) →
      ∃ A : Fin m → Fin n, EFX v A) :=
  ⟨fun _ h => efx_of_envyFree v hv h,
   fun _ h => ef1_of_efx v hv h,
   exists_efx_of_goods_le_agents v hv,
   fun hn hd => exists_efx_of_disjoint_supports v hv hn hd⟩

#print axioms efx_of_envyFree
#print axioms ef1_of_efx
#print axioms efx_of_bundle_card_le_one
#print axioms exists_efx_of_goods_le_agents
#print axioms exists_efx_of_disjoint_supports
#print axioms exists_efx_one_agent
#print axioms main_subcase

end EfxSubcases
