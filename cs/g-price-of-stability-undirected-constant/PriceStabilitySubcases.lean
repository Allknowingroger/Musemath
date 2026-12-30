import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Constant price of stability for undirected network design — subcases
(explicitly non-progress)

Stated problem: in undirected network design games with fair
(equal) cost sharing, is the price of stability bounded by a
constant independent of the number of players?

This file uses its own explicit abstract definitions: finitely
many players, each choosing a finite set of edges (abstracting a
path), each used edge's cost split equally among its users.
It is **not** claimed as a proof of the posed target: whether a
constant bound holds is untouched.  What is proved is the
classical potential-function picture: the game is an exact
potential game for `Φ = ∑ e, c e * H (users e)`, a potential
minimiser is a pure Nash equilibrium, player costs sum to the
social cost, and some Nash equilibrium has social cost at most
`H n` times any profile's social cost (`n` = number of players)
— the harmonic, not constant, bound.

Genuine attempt (side probes, not formalised, pos88_search.py):
exact enumeration of all profiles/Nash equilibria on small
complete graphs with random edge costs, and hill-climbing edge
costs to maximise the exact price-of-stability ratio; no ratio
near a growing lower bound and no constant-bound argument was
found (details in the README).
-/

namespace PriceStabilitySubcases

open Finset Function

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- Harmonic number `H k = 1 + 1/2 + … + 1/k`. -/
noncomputable def harm (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1)

theorem harm_zero : harm 0 = 0 := by simp [harm]

theorem harm_succ (k : ℕ) : harm (k + 1) = harm k + 1 / (k + 1 : ℝ) := by
  simp [harm, Finset.sum_range_succ]

theorem harm_one : harm 1 = 1 := by simp [harm]

theorem harm_two : harm 2 = 3 / 2 := by
  norm_num [harm, Finset.sum_range_succ]

theorem one_le_harm {k : ℕ} (hk : 1 ≤ k) : 1 ≤ harm k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [harm_succ]
  have h1 : (0 : ℝ) ≤ harm m := by
    apply Finset.sum_nonneg
    intro j _
    positivity
  have h2 : (0 : ℝ) ≤ 1 / (m + 1 : ℝ) := by positivity
  by_cases hm : m = 0
  · subst hm; simp [harm]
  · have : harm m ≥ 1 := by
      -- first term of the sum is 1
      have hmem : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      calc (1 : ℝ) = (1 : ℝ) / ((0 : ℕ) + 1) := by norm_num
        _ ≤ harm m := by
            unfold harm
            exact Finset.single_le_sum
              (f := fun j : ℕ => (1 : ℝ) / (j + 1)) (fun j _ => by positivity) hmem
    linarith

theorem harm_mono {a b : ℕ} (h : a ≤ b) : harm a ≤ harm b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
      have : harm (a + (d + 1)) = harm (a + d) + 1 / (a + d + 1 : ℝ) := by
        have h := harm_succ (a + d)
        convert h using 2 <;> push_cast <;> ring
      rw [this]
      have : (0 : ℝ) ≤ 1 / (a + d + 1 : ℝ) := by positivity
      linarith

theorem harm_le (k : ℕ) : harm k ≤ k := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
      rw [harm_succ]
      have h : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0:ℝ) < k + 1)]
        have : (1 : ℝ) ≤ k + 1 := by
          have hk : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
          linarith
        exact this
      push_cast
      linarith

/-- Number of players whose chosen edge set contains `e`. -/
def users (S : ι → Finset E) (e : E) : ℕ :=
  (Finset.univ.filter (fun i => e ∈ S i)).card

omit [DecidableEq ι] [Fintype E] in
theorem users_le (S : ι → Finset E) (e : E) : users S e ≤ Fintype.card ι := by
  unfold users
  calc (Finset.univ.filter (fun i => e ∈ S i)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = Fintype.card ι := Finset.card_univ

omit [DecidableEq ι] [Fintype E] in
theorem users_pos_of_mem {S : ι → Finset E} {i : ι} {e : E} (h : e ∈ S i) :
    1 ≤ users S e := by
  unfold users
  apply Finset.card_pos.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩

/-- Fair-share cost paid by player `i`. -/
noncomputable def playerCost (c : E → ℝ) (S : ι → Finset E) (i : ι) : ℝ :=
  ∑ e ∈ S i, c e / users S e

/-- Social cost: total cost of used edges. -/
def social (c : E → ℝ) (S : ι → Finset E) : ℝ :=
  ∑ e : E, if users S e = 0 then 0 else c e

/-- Rosenthal potential with harmonic weights. -/
noncomputable def potential (c : E → ℝ) (S : ι → Finset E) : ℝ :=
  ∑ e : E, c e * harm (users S e)

def IsNash (c : E → ℝ) (S : ι → Finset E) : Prop :=
  ∀ (i : ι) (T : Finset E), playerCost c S i ≤ playerCost c (update S i T) i

omit [DecidableEq ι] [Fintype E] in
/-- Indicator form of the user count, for deviation bookkeeping. -/
theorem users_eq_sum (S : ι → Finset E) (e : E) :
    users S e = ∑ i : ι, if e ∈ S i then 1 else 0 := by
  unfold users
  rw [Finset.card_filter]

omit [Fintype E] in
theorem users_update_add (S : ι → Finset E) (i : ι) (T : Finset E) (e : E) :
    users (update S i T) e + (if e ∈ S i then 1 else 0)
      = users S e + (if e ∈ T then 1 else 0) := by
  rw [users_eq_sum, users_eq_sum,
      ← Finset.add_sum_erase Finset.univ
        (fun j => if e ∈ update S i T j then 1 else 0) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun j => if e ∈ S j then 1 else 0) (Finset.mem_univ i)]
  have hdiff : (∑ j ∈ Finset.univ.erase i, if e ∈ update S i T j then 1 else 0)
      = ∑ j ∈ Finset.univ.erase i, if e ∈ S j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [update_of_ne hji]
  rw [hdiff, update_self]
  omega

/-- Exact potential identity: a unilateral deviation changes the
potential by exactly the deviator's cost change. -/
theorem potential_update_sub (c : E → ℝ) (S : ι → Finset E) (i : ι)
    (T : Finset E) :
    potential c (update S i T) - potential c S
      = playerCost c (update S i T) i - playerCost c S i := by
  have hcost : ∀ (S' : ι → Finset E) (U : Finset E),
      (∑ e : E, if e ∈ U then c e / users S' e else 0)
        = ∑ e ∈ U, c e / users S' e := by
    intro S' U
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  unfold potential playerCost
  rw [update_self, ← hcost (update S i T) T, ← hcost S (S i)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hcount := users_update_add S i T e
  by_cases hS : e ∈ S i <;> by_cases hT : e ∈ T
  · simp [hS, hT] at hcount ⊢
    rw [hcount]; ring
  · simp [hS, hT] at hcount ⊢
    -- users drops by one: k = k' + 1
    obtain ⟨k, hk⟩ : ∃ k, users S e = k + 1 ∧ users (update S i T) e = k :=
      ⟨users (update S i T) e, by omega, rfl⟩
    rw [hk.1, hk.2, harm_succ]
    field_simp
    push_cast
    ring
  · simp [hS, hT] at hcount ⊢
    obtain ⟨k, hk⟩ : ∃ k, users (update S i T) e = k + 1 ∧ users S e = k :=
      ⟨users S e, by omega, rfl⟩
    rw [hk.1, hk.2, harm_succ]
    field_simp
    push_cast
    ring
  · simp [hS, hT] at hcount ⊢
    rw [hcount]; ring

/-- A potential minimiser is a pure Nash equilibrium. -/
theorem isNash_of_potential_min {c : E → ℝ} {S : ι → Finset E}
    (hmin : ∀ S' : ι → Finset E, potential c S ≤ potential c S') :
    IsNash c S := by
  intro i T
  have h := potential_update_sub c S i T
  have hle := hmin (update S i T)
  linarith

/-- Pure Nash equilibria exist (finite exact potential game). -/
theorem exists_isNash (c : E → ℝ) : ∃ S : ι → Finset E, IsNash c S := by
  obtain ⟨S, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (ι → Finset E))
      (potential c) ⟨fun _ => ∅, Finset.mem_univ _⟩
  exact ⟨S, isNash_of_potential_min (fun S' => hmin S' (Finset.mem_univ S'))⟩

omit [DecidableEq ι] in
/-- Player costs sum to the social cost. -/
theorem sum_playerCost (c : E → ℝ) (S : ι → Finset E) :
    ∑ i : ι, playerCost c S i = social c S := by
  have hcost : ∀ i : ι, playerCost c S i
      = ∑ e : E, if e ∈ S i then c e / users S e else 0 := by
    intro i
    unfold playerCost
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun i _ => hcost i), Finset.sum_comm]
  unfold social
  apply Finset.sum_congr rfl
  intro e _
  by_cases hk : users S e = 0
  · simp only [hk, if_true]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : e ∈ S i
    · exact absurd hk (by have := users_pos_of_mem hi; omega)
    · simp [hi]
  · simp only [hk, if_false]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hk' : (Finset.univ.filter (fun a => e ∈ S a)).card ≠ 0 := hk
    have hkR : ((Finset.univ.filter (fun a => e ∈ S a)).card : ℝ) ≠ 0 := by
      exact_mod_cast hk'
    unfold users
    field_simp

omit [DecidableEq ι] in
theorem social_le_potential {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (S : ι → Finset E) : social c S ≤ potential c S := by
  unfold social potential
  apply Finset.sum_le_sum
  intro e _
  by_cases hk : users S e = 0
  · simp [hk, harm_zero]
  · simp only [hk, if_false]
    have h1 : (1 : ℝ) ≤ harm (users S e) :=
      one_le_harm (by omega)
    calc c e = c e * 1 := by ring
      _ ≤ c e * harm (users S e) :=
          mul_le_mul_of_nonneg_left h1 (hc e)

omit [DecidableEq ι] in
theorem potential_le_harm_mul_social {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (S : ι → Finset E) :
    potential c S ≤ harm (Fintype.card ι) * social c S := by
  unfold social potential
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases hk : users S e = 0
  · simp [hk, harm_zero]
  · simp only [hk, if_false]
    convert mul_le_mul_of_nonneg_left (harm_mono (users_le S e)) (hc e) using 1
    ring

/-- Harmonic price-of-stability bound: some Nash equilibrium has
social cost at most `H n` times any given profile's social cost.
This is the classical logarithmic bound, not a constant bound. -/
theorem exists_isNash_social_le {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (O : ι → Finset E) :
    ∃ S : ι → Finset E, IsNash c S ∧
      social c S ≤ harm (Fintype.card ι) * social c O := by
  obtain ⟨S, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (ι → Finset E))
      (potential c) ⟨fun _ => ∅, Finset.mem_univ _⟩
  refine ⟨S, isNash_of_potential_min (fun S' => hmin S' (Finset.mem_univ S')), ?_⟩
  calc social c S ≤ potential c S := social_le_potential hc S
    _ ≤ potential c O := hmin O (Finset.mem_univ O)
    _ ≤ harm (Fintype.card ι) * social c O :=
        potential_le_harm_mul_social hc O

theorem main_subcase {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (O : ι → Finset E) :
    (∃ S : ι → Finset E, IsNash c S) ∧
    (∃ S : ι → Finset E, IsNash c S ∧
      social c S ≤ harm (Fintype.card ι) * social c O) ∧
    harm 2 = 3 / 2 :=
  ⟨exists_isNash c, exists_isNash_social_le hc O, harm_two⟩

#print axioms harm_succ
#print axioms one_le_harm
#print axioms harm_mono
#print axioms potential_update_sub
#print axioms isNash_of_potential_min
#print axioms exists_isNash
#print axioms sum_playerCost
#print axioms social_le_potential
#print axioms potential_le_harm_mul_social
#print axioms exists_isNash_social_le
#print axioms main_subcase

end PriceStabilitySubcases
