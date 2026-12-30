import Mathlib.Tactic

/-!
Non-progress subcases for
`molecular-graph-global-rigidity-conjecture`
(Left to Solve chemistry iteration 30, entry 620; general
catalogue).

Posed target (catalogue title): when do bond lengths and bond
angles determine a molecule's shape?  No exact statement was
extracted (desk outage; chosen from stored catalogue ID/title
metadata, `known` fields not printed).  Own explicit
definitions below: points in `Fin 3 → ℝ`, squared distance,
reflection in a coordinate plane, and abstract counting
shadows for bond/angle constraints against the `3n - 6`
degrees of freedom.  This does **not** claim the posed
problem, which is untouched: no characterisation of globally
rigid molecular graphs is proved or refuted.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace MolecularRigiditySubcases

/-- A point of three-dimensional space. -/
abbrev Vec := Fin 3 → ℝ

/-- Dot product. -/
def dot (u v : Vec) : ℝ := ∑ i, u i * v i

/-- Squared length. -/
def normSq (v : Vec) : ℝ := dot v v

/-- Squared distance between two atoms. -/
def distSq (a b : Vec) : ℝ := normSq (a - b)

theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  simp [dot, mul_comm]

theorem normSq_nonneg (v : Vec) : 0 ≤ normSq v := by
  simp only [normSq, dot, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _)

theorem normSq_eq_zero {v : Vec} (h : normSq v = 0) : v = 0 := by
  have h3 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simpa [normSq, dot, Fin.sum_univ_three, sq] using h
  have h0 : v 0 = 0 := by
    have := add_eq_zero_iff_of_nonneg (sq_nonneg (v 0))
      (add_nonneg (sq_nonneg (v 1)) (sq_nonneg (v 2)))
    exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp (this.mp (by linarith [h3])).1
  have h1 : v 1 = 0 := by
    have h' : v 1 ^ 2 + v 2 ^ 2 = 0 := by
      have := h3; rw [h0] at this; simpa using this
    have := add_eq_zero_iff_of_nonneg (sq_nonneg (v 1)) (sq_nonneg (v 2))
    exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp (this.mp h').1
  have h2 : v 2 = 0 := by
    have := h3; rw [h0, h1] at this
    simpa using this
  funext i
  fin_cases i <;> simp [h0, h1, h2]

theorem distSq_nonneg (a b : Vec) : 0 ≤ distSq a b :=
  normSq_nonneg _

theorem distSq_self (a : Vec) : distSq a a = 0 := by
  simp [distSq, normSq, dot]

theorem distSq_comm (a b : Vec) : distSq a b = distSq b a := by
  simp [distSq, normSq, dot, Fin.sum_univ_three]
  ring

/-- Law of cosines at atom `b`: the squared distance between
the two neighbours `a` and `c` is determined by the two bond
lengths and the angle at `b` (through the dot product).  So
bond lengths plus bond angles determine all squared distances
between atoms at graph distance two. -/
theorem law_of_cosines (a b c : Vec) :
    distSq a c =
      distSq a b + distSq c b - 2 * dot (a - b) (c - b) := by
  simp [distSq, normSq, dot, Fin.sum_univ_three, Pi.sub_apply]
  ring

/-- Congruence form: equal bond lengths and equal angle dot
product give equal neighbour--neighbour squared distance. -/
theorem neighbour_distance_determined {a b c a' b' c' : Vec}
    (h1 : distSq a b = distSq a' b')
    (h2 : distSq c b = distSq c' b')
    (h3 : dot (a - b) (c - b) = dot (a' - b') (c' - b')) :
    distSq a c = distSq a' c' := by
  conv_lhs => rw [law_of_cosines a b c]
  conv_rhs => rw [law_of_cosines a' b' c']
  rw [h1, h2, h3]

/-- Right angle at `b`: Pythagoras. -/
theorem pythagoras {a b c : Vec} (h : dot (a - b) (c - b) = 0) :
    distSq a c = distSq a b + distSq c b := by
  rw [law_of_cosines, h]; ring

/-- Reflection in the third coordinate plane: the mirror
ambiguity that bond lengths and angles alone cannot remove. -/
def refl (v : Vec) : Vec := ![v 0, v 1, -v 2]

theorem refl_distSq (a b : Vec) :
    distSq (refl a) (refl b) = distSq a b := by
  simp [distSq, normSq, dot, refl, Fin.sum_univ_three, Pi.sub_apply]
  ring

theorem refl_fixes_plane {v : Vec} (h : v 2 = 0) : refl v = v := by
  funext i
  fin_cases i <;> simp [refl, h]

theorem refl_moves_apex :
    refl ![0, 0, 1] = ![0, 0, -1] ∧ refl ![0, 0, 1] ≠ ![0, 0, 1] := by
  constructor
  · funext i; fin_cases i <;> simp [refl]
  · intro h
    have := congrFun h 2
    simp [refl] at this
    norm_num at this

/-- Translation invariance of all bond lengths. -/
theorem distSq_add_left (t a b : Vec) :
    distSq (t + a) (t + b) = distSq a b := by
  simp [distSq]

/-- Scaling: squared distances scale by the square. -/
theorem distSq_smul (s : ℝ) (a b : Vec) :
    distSq (s • a) (s • b) = s ^ 2 * distSq a b := by
  simp [distSq, normSq, dot, Fin.sum_univ_three, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Explicit regular tetrahedron: all six squared distances
equal `8`, so its shape is fixed by bond lengths alone. -/
theorem tetrahedron_distances :
    distSq ![1, 1, 1] ![1, -1, -1] = 8 ∧
    distSq ![1, 1, 1] ![-1, 1, -1] = 8 ∧
    distSq ![1, 1, 1] ![-1, -1, 1] = 8 ∧
    distSq ![1, -1, -1] ![-1, 1, -1] = 8 ∧
    distSq ![1, -1, -1] ![-1, -1, 1] = 8 ∧
    distSq ![-1, 1, -1] ![-1, -1, 1] = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [distSq, normSq, dot, Fin.sum_univ_three, Pi.sub_apply] <;>
    norm_num

/-- Counting shadow: a path on `n ≥ 4` atoms has `2n - 3`
bond/angle constraints (graph-square edges), strictly fewer
than the `3n - 6` degrees of freedom, so it cannot be rigid
by counting alone. -/
theorem path_counting {n : ℕ} (hn : 4 ≤ n) : 2 * n - 3 < 3 * n - 6 := by
  omega

/-- Counting shadow: a cycle has `2n` bond/angle constraints,
which reach `3n - 6` only for `n ≤ 6`. -/
theorem cycle_counting {n : ℕ} (hn : 7 ≤ n) : 2 * n < 3 * n - 6 := by
  omega

theorem cycle_counting_small {n : ℕ} (hn : n ≤ 6) :
    3 * n - 6 ≤ 2 * n := by
  omega

/-- Angles at an atom of degree `d`: `d(d-1)/2` of them;
values for carbon-like degrees. -/
theorem angle_counts :
    2 * (2 - 1) / 2 = 1 ∧ 3 * (3 - 1) / 2 = 3 ∧
    4 * (4 - 1) / 2 = 6 := by
  decide

/-- Maximum degree four (carbon): bonds `m ≤ 2n` from
`2m ≤ 4n`, angles at most `6n`, so counting never rules out
rigidity for saturated frameworks; structure must decide. -/
theorem carbon_bond_bound {m n : ℕ} (h : 2 * m ≤ 4 * n) :
    m ≤ 2 * n := by
  omega

theorem carbon_counting_not_obstructed {n : ℕ} (hn : 4 ≤ n) :
    3 * n - 6 ≤ 2 * n + 6 * n := by
  omega

/-- Redundant rigidity counting: if removing any one of `k`
constraints still leaves at least `3n - 6`, then
`k ≥ 3n - 5`. -/
theorem redundant_counting {k n : ℕ} (h : 3 * n - 6 ≤ k - 1)
    (hk : 1 ≤ k) : 3 * n - 5 ≤ k := by
  omega

/-- Complete graph: twice the pair count is `n(n-1)`, at
least twice `3n - 6` for `n ≥ 4`. -/
theorem complete_counting {n : ℕ} (hn : 4 ≤ n) :
    2 * (3 * n - 6) ≤ n * (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hexp : (m + 4) * (m + 4 - 1) = m * m + 7 * m + 12 := by
    have h1 : m + 4 - 1 = m + 3 := by omega
    rw [h1]; ring
  rw [hexp]
  omega

/-- Search ordering (rigidity30_search.py): path10 square
rank 17 < 24, cycle6 rank 12 = 12, cycle7 rank 14 < 15,
cube/grid3x3/prism ranks meet `3n - 6`. -/
theorem search_ordering :
    17 < 24 ∧ 12 = 3 * 6 - 6 ∧ 14 < 3 * 7 - 6 ∧
    18 = 3 * 8 - 6 ∧ 21 = 3 * 9 - 6 ∧ 24 = 3 * 10 - 6 := by
  decide

theorem scale_window :
    3 * 4 - 6 = 6 ∧ 2 * 10 - 3 = 17 ∧ 2 * 6 = 12 ∧
    3 * 12 - 6 = 30 := by
  decide

theorem main_subcase :
    (∀ a b c : Vec,
      distSq a c =
        distSq a b + distSq c b - 2 * dot (a - b) (c - b)) ∧
    (∀ a b : Vec, distSq (refl a) (refl b) = distSq a b) ∧
    (∀ n : ℕ, 7 ≤ n → 2 * n < 3 * n - 6) :=
  ⟨law_of_cosines, refl_distSq, fun _ hn => cycle_counting hn⟩

#print axioms dot_comm
#print axioms normSq_nonneg
#print axioms normSq_eq_zero
#print axioms distSq_nonneg
#print axioms distSq_self
#print axioms distSq_comm
#print axioms law_of_cosines
#print axioms neighbour_distance_determined
#print axioms pythagoras
#print axioms refl_distSq
#print axioms refl_fixes_plane
#print axioms refl_moves_apex
#print axioms distSq_add_left
#print axioms distSq_smul
#print axioms tetrahedron_distances
#print axioms path_counting
#print axioms cycle_counting
#print axioms cycle_counting_small
#print axioms angle_counts
#print axioms carbon_bond_bound
#print axioms carbon_counting_not_obstructed
#print axioms redundant_counting
#print axioms complete_counting
#print axioms search_ordering
#print axioms scale_window
#print axioms main_subcase

end MolecularRigiditySubcases
