import Mathlib.Tactic

/-!
# co-context-free-period-growth — subcases (explicitly non-progress)

Stated problem: how large can finite orders get in a co-context-free
group?  Catalogue known: `exp(C n^4)` for all such groups, and
`exp(C n^2)` is reached by Thompson's group `V`.  Own explicit
definitions below; not claimed as a proof of the posed target.  No
co-context-free group, word length, or period-growth bound is
formalised; only elementary finite-order shadows.

Genuine attempt (side probe, period117_search.py, not formalised):
exact Landau values `g(n)` (maximal order in `S_n`) by prime-power
DP give `log g(n) / sqrt(n log n)` rising from `0.632` at `n = 5`
to `1.002` at `n = 1000`; on quadratic support `N = n^2`,
`log g(N) / n` is only `1.428`–`2.604` for `n = 5`–`30`, i.e.
permutation cycle structure on polynomial support yields at most
`exp(O(n sqrt(log n)))`, far below the `exp(C n^2)` scale, so a
different mechanism is needed.  `log lcm(1..n) / n` is `0.94`–`1.03`
for `n = 50`–`1000`; random permutations have mean log order
`3.593`/`5.926`/`8.105`/`10.524` at `n = 20`/`50`/`100`/`200`,
well below the Landau maxima.  No upper bound and no construction
found.
-/

namespace PeriodGrowth

variable {G : Type*} [Group G]

/-- Own definition: every element has order at most `B`. -/
def PeriodBound (B : ℕ) : Prop :=
  ∀ x : G, orderOf x ≤ B

/-- Own definition: orders are bounded by `F` of an abstract length. -/
def GrowthBound (F : ℕ → ℕ) (len : G → ℕ) : Prop :=
  ∀ x : G, orderOf x ≤ F (len x)

theorem orderOf_inv_eq (x : G) : orderOf x⁻¹ = orderOf x :=
  orderOf_inv x

theorem orderOf_conj_eq (g x : G) : orderOf (g * x * g⁻¹) = orderOf x := by
  have h : (g * x * g⁻¹) = MulAut.conj g x := by
    simp [MulAut.conj_apply]
  rw [h]
  exact (MulAut.conj g).orderOf_eq x

theorem orderOf_pow_dvd' (x : G) (n : ℕ) : orderOf (x ^ n) ∣ orderOf x :=
  orderOf_pow_dvd n

theorem orderOf_pow_le_of_pos (x : G) (n : ℕ) (h : 0 < orderOf x) :
    orderOf (x ^ n) ≤ orderOf x :=
  Nat.le_of_dvd h (orderOf_pow_dvd n)

theorem pow_eq_one_of_dvd (x : G) {n : ℕ} (h : orderOf x ∣ n) : x ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp h

/-- Distinct powers below the order: the cyclic shadow of a period. -/
theorem pow_injOn_range (x : G) :
    Set.InjOn (fun i : ℕ => x ^ i) (Finset.range (orderOf x)) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hmod : i ≡ j [MOD orderOf x] := pow_eq_pow_iff_modEq.mp hij
  exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj

theorem card_powers [DecidableEq G] (x : G) :
    (Finset.image (fun i : ℕ => x ^ i) (Finset.range (orderOf x))).card
      = orderOf x := by
  rw [Finset.card_image_of_injOn (pow_injOn_range x), Finset.card_range]

/-- Commuting periods combine through the lcm, not the product. -/
theorem orderOf_mul_dvd_lcm' {x y : G} (h : Commute x y) :
    orderOf (x * y) ∣ Nat.lcm (orderOf x) (orderOf y) :=
  h.orderOf_mul_dvd_lcm

theorem orderOf_mul_eq_mul_of_coprime {x y : G} (h : Commute x y)
    (hco : (orderOf x).Coprime (orderOf y)) :
    orderOf (x * y) = orderOf x * orderOf y :=
  h.orderOf_mul_eq_mul_orderOf_of_coprime hco

/-- A uniform period bound gives a uniform exponent `B !`. -/
theorem pow_factorial_eq_one_of_periodBound {B : ℕ} (hB : PeriodBound (G := G) B)
    (hpos : ∀ x : G, 0 < orderOf x) (x : G) : x ^ (Nat.factorial B) = 1 := by
  apply pow_eq_one_of_dvd
  exact Nat.dvd_factorial (hpos x) (hB x)

/-- Growth bounds are monotone in the bounding function. -/
theorem growthBound_mono {F F' : ℕ → ℕ} {len : G → ℕ}
    (h : GrowthBound (G := G) F len) (hFF : ∀ n, F n ≤ F' n) :
    GrowthBound (G := G) F' len :=
  fun x => le_trans (h x) (hFF (len x))

/-- A growth bound at a fixed length is a period bound there. -/
theorem orderOf_le_of_growthBound {F : ℕ → ℕ} {len : G → ℕ}
    (h : GrowthBound (G := G) F len) (x : G) : orderOf x ≤ F (len x) :=
  h x

section Finite

variable [Fintype G]

theorem orderOf_le_card (x : G) : orderOf x ≤ Fintype.card G :=
  Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card

theorem orderOf_dvd_card' (x : G) : orderOf x ∣ Fintype.card G :=
  orderOf_dvd_card

theorem pow_card_eq_one (x : G) : x ^ Fintype.card G = 1 :=
  pow_eq_one_of_dvd x orderOf_dvd_card

theorem periodBound_card : PeriodBound (G := G) (Fintype.card G) :=
  fun x => orderOf_le_card x

theorem orderOf_mul_le_lcm {x y : G} (h : Commute x y) :
    orderOf (x * y) ≤ Nat.lcm (orderOf x) (orderOf y) := by
  apply Nat.le_of_dvd _ h.orderOf_mul_dvd_lcm
  exact Nat.lcm_pos (orderOf_pos x) (orderOf_pos y)

end Finite

/-- Main subcase: finite groups have period at most their card,
commuting periods combine by lcm, and powers below the period are
distinct.  Explicitly non-progress for co-context-free groups. -/
theorem main_subcase [Fintype G] [DecidableEq G] (x y : G) (h : Commute x y) :
    orderOf x ≤ Fintype.card G
      ∧ orderOf (x * y) ≤ Nat.lcm (orderOf x) (orderOf y)
      ∧ (Finset.image (fun i : ℕ => x ^ i) (Finset.range (orderOf x))).card
          = orderOf x
      ∧ x ^ Fintype.card G = 1 :=
  ⟨orderOf_le_card x, orderOf_mul_le_lcm h, card_powers x, pow_card_eq_one x⟩

#print axioms orderOf_inv_eq
#print axioms orderOf_conj_eq
#print axioms orderOf_pow_dvd'
#print axioms orderOf_pow_le_of_pos
#print axioms pow_eq_one_of_dvd
#print axioms pow_injOn_range
#print axioms card_powers
#print axioms orderOf_mul_dvd_lcm'
#print axioms orderOf_mul_eq_mul_of_coprime
#print axioms pow_factorial_eq_one_of_periodBound
#print axioms growthBound_mono
#print axioms orderOf_le_of_growthBound
#print axioms orderOf_le_card
#print axioms orderOf_dvd_card'
#print axioms pow_card_eq_one
#print axioms periodBound_card
#print axioms orderOf_mul_le_lcm
#print axioms main_subcase

end PeriodGrowth
