import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# integer-mult-linear-circuits — non-progress subcases (entry 547)

Own explicit definitions.  Whether `n`-bit integer
multiplication has Boolean circuits of linear size `O(n)` is
untouched; no linear-size construction and no superlinear
lower bound is given here.  Catalogue known: `O(n log n)`
circuits (Harvey–van der Hoeven); no superlinear lower bound.

Proved: the product of two `n`-bit numbers is below `2^(2n)`,
its high and low `n`-bit halves are below `2^n`, and the low
half depends only on the low halves of the factors; the
maximum product `(2^n - 1)^2` needs the top bit for `n ≥ 2`;
the least significant product bit is the AND of the least
significant factor bits; adding `2^i` to one factor changes
the product by exactly `2^i * y` (sensitivity), and every
input bit position can influence the middle output bit
`n - 1`; the Karatsuba identity; the Karatsuba leaf-AND count
on `2^k` bits is `3^k`, whose square exceeds `(2^k)^3` for `k ≥ 1`; the
schoolbook partial-product AND count is `n^2`; and the
`n log n` scale exceeds any fixed linear bound `C * n` once
`log₂ n > C`.  `main_subcase` combines width, sensitivity and
the Karatsuba count.
-/

namespace MultCircuitSubcases

/-- The `k`-th binary digit of `m`. -/
def bit (m k : ℕ) : ℕ := (m / 2 ^ k) % 2

theorem bit_lt_two (m k : ℕ) : bit m k < 2 := by
  unfold bit
  exact Nat.mod_lt _ (by norm_num)

theorem mul_lt_pow_two_mul {x y n : ℕ} (hx : x < 2 ^ n)
    (hy : y < 2 ^ n) : x * y < 2 ^ (2 * n) := by
  have h : x * y < 2 ^ n * 2 ^ n :=
    Nat.mul_lt_mul'' hx hy
  rw [← pow_add] at h
  have hnn : n + n = 2 * n := by ring
  rwa [hnn] at h

theorem high_lt {x y n : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    (x * y) / 2 ^ n < 2 ^ n := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h := mul_lt_pow_two_mul hx hy
  have h2 : (2 : ℕ) ^ (2 * n) = 2 ^ n * 2 ^ n := by
    rw [← pow_add]; ring_nf
  omega

theorem low_lt (x y n : ℕ) : (x * y) % 2 ^ n < 2 ^ n :=
  Nat.mod_lt _ (by positivity)

theorem low_mul_mod (x y n : ℕ) :
    ((x % 2 ^ n) * (y % 2 ^ n)) % 2 ^ n = (x * y) % 2 ^ n := by
  conv_rhs => rw [Nat.mul_mod]

theorem max_product_top_bit {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 * n - 1) ≤ (2 ^ n - 1) ^ 2 := by
  have ha : 4 ≤ 2 ^ n := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h : 2 ^ (2 * n - 1) * 2 = (2 ^ n) ^ 2 := by
    have : 2 * n - 1 + 1 = 2 * n := by omega
    calc 2 ^ (2 * n - 1) * 2 = 2 ^ (2 * n - 1 + 1) := by
          rw [pow_succ]
      _ = 2 ^ (2 * n) := by rw [this]
      _ = (2 ^ n) ^ 2 := by rw [pow_mul']
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 4 := ⟨2 ^ n - 4, by omega⟩
  rw [hm] at h ⊢
  have hsub : m + 4 - 1 = m + 3 := by omega
  rw [hsub]
  nlinarith [h]

theorem bit_zero_mul (x y : ℕ) :
    bit (x * y) 0 = bit x 0 * bit y 0 := by
  have hx : x % 2 ≤ 1 := by omega
  have hy : y % 2 ≤ 1 := by omega
  have hprod : (x % 2) * (y % 2) < 2 := by have := Nat.mul_le_mul hx hy; omega
  simp [bit, Nat.mul_mod, Nat.mod_eq_of_lt hprod]

theorem add_pow_mul (x y i : ℕ) :
    (x + 2 ^ i) * y = x * y + 2 ^ i * y := by ring

theorem sensitivity_ne {x y i : ℕ} (hy : 0 < y) :
    (x + 2 ^ i) * y ≠ x * y := by
  rw [add_pow_mul]
  have : 0 < 2 ^ i * y := by positivity
  omega

/-- Every bit position `i < n` of the first factor can
influence the middle output bit `n - 1`: with
`y = 2^(n-1-i)`, changing `x` from `0` to `2^i` changes the
product from `0` to `2^(n-1)`. -/
theorem middle_bit_influenced {n i : ℕ} (hi : i < n) :
    bit (0 * 2 ^ (n - 1 - i)) (n - 1) ≠
      bit (2 ^ i * 2 ^ (n - 1 - i)) (n - 1) := by
  have hprod : 2 ^ i * 2 ^ (n - 1 - i) = 2 ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hprod]
  simp [bit]

theorem karatsuba_identity (a b c d : ℤ) :
    (a + b) * (c + d) - a * c - b * d = a * d + b * c := by
  ring

/-- Karatsuba leaf-AND count, modelled on powers of two:
`T 0 = 1`, `T (k+1) = 3 * T k` for `2^(k+1)`-bit inputs. -/
def karatsubaLeaf : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * karatsubaLeaf k

theorem karatsubaLeaf_eq (k : ℕ) : karatsubaLeaf k = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [karatsubaLeaf, ih, pow_succ]; ring

theorem karatsuba_superlinear_scale {k : ℕ} (hk : 0 < k) :
    (2 ^ k) ^ 3 < (karatsubaLeaf k) ^ 2 := by
  rw [karatsubaLeaf_eq]
  have h1 : (2 ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
  have h2 : (3 ^ k) ^ 2 = 9 ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  rw [h1, h2]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

theorem schoolbook_and_count (n : ℕ) :
    (Finset.range n ×ˢ Finset.range n).card = n ^ 2 := by
  simp [Finset.card_product, sq]

theorem linear_lt_nlogn_scale {C k : ℕ} (hC : C < k) :
    C * 2 ^ k < 2 ^ k * k := by
  rw [mul_comm C (2 ^ k)]
  exact Nat.mul_lt_mul_of_pos_left hC (by positivity)

theorem shift_mul (x y k : ℕ) :
    (2 ^ k * x) * y = 2 ^ k * (x * y) := by ring

theorem split_product (a b c d k : ℕ) :
    (a + 2 ^ k * b) * (c + 2 ^ k * d)
      = a * c + 2 ^ k * (a * d + b * c) + 2 ^ (2 * k) * (b * d) := by
  ring

theorem main_subcase {x y n i : ℕ} (hx : x < 2 ^ n)
    (hy : y < 2 ^ n) (hy0 : 0 < y) (hi : i < n) :
    x * y < 2 ^ (2 * n) ∧ (x + 2 ^ i) * y ≠ x * y ∧
      bit (0 * 2 ^ (n - 1 - i)) (n - 1) ≠
        bit (2 ^ i * 2 ^ (n - 1 - i)) (n - 1) ∧
      (2 ^ n) ^ 3 < (karatsubaLeaf n) ^ 2 :=
  ⟨mul_lt_pow_two_mul hx hy, sensitivity_ne hy0,
    middle_bit_influenced hi, karatsuba_superlinear_scale (by omega)⟩

#print axioms bit_lt_two
#print axioms mul_lt_pow_two_mul
#print axioms high_lt
#print axioms low_lt
#print axioms low_mul_mod
#print axioms max_product_top_bit
#print axioms bit_zero_mul
#print axioms add_pow_mul
#print axioms sensitivity_ne
#print axioms middle_bit_influenced
#print axioms karatsuba_identity
#print axioms karatsubaLeaf_eq
#print axioms karatsuba_superlinear_scale
#print axioms schoolbook_and_count
#print axioms linear_lt_nlogn_scale
#print axioms shift_mul
#print axioms split_product
#print axioms main_subcase

end MultCircuitSubcases
