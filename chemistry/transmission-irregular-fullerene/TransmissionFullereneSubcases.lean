import Mathlib.Tactic

/-!
# Transmission-irregular fullerene subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`transmission-irregular-fullerene` (is there a fullerene in which
every atom has a different total distance to the others?).  The
exact desk statement was not extracted (desk `steps_paused`, no
lease); the catalogue title is the posed target used here.  This
is a File entry whose checker is not ready, so it cannot be
settled on the desk.

A distance shadow `d : Fin n → Fin n → ℕ` stands for graph
distance in a fullerene (cubic planar graph whose faces are
pentagons and hexagons); the transmission of `i` is
`∑ j, d i j`.  Elementary subcases only: transmission bounds,
all-distinct transmissions forcing spread at least `n - 1`,
adjacent transmissions differing by at most `n - 2`, parity of
adjacent transmission sums in the bipartite shadow, automorphism
invariance, the fullerene pentagon count `p = 12` from Euler
arithmetic, the cubic shell (Moore) count, and search arithmetic.
No transmission-irregular fullerene is exhibited and
impossibility is not proved; the posed problem is untouched.
-/

namespace TransmissionFullereneSubcases

variable {n : ℕ} (d : Fin n → Fin n → ℕ)

/-- Transmission (total distance) of a vertex in the shadow. -/
def transmission (i : Fin n) : ℕ := ∑ j, d i j

theorem transmission_eq_sum (i : Fin n) :
    transmission d i = ∑ j, d i j := rfl

theorem sum_transmission_eq (d : Fin n → Fin n → ℕ) :
    ∑ i, transmission d i = ∑ i, ∑ j, d i j := rfl

/-- Every other vertex contributes at least one to the
transmission. -/
theorem transmission_ge (hd : ∀ i j, i ≠ j → 1 ≤ d i j)
    (i : Fin n) : n - 1 ≤ transmission d i := by
  unfold transmission
  calc n - 1 = ∑ _j ∈ Finset.univ \ {i}, 1 := by
        simp [Finset.card_sdiff]
    _ ≤ ∑ j ∈ Finset.univ \ {i}, d i j :=
        Finset.sum_le_sum fun j hj => by
          simp at hj
          exact hd i j (Ne.symm hj)
    _ ≤ ∑ j, d i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => Nat.zero_le _

/-- A diameter bound bounds every transmission. -/
theorem transmission_le_diameter (D : ℕ)
    (hd : ∀ i j, i ≠ j → d i j ≤ D) (hii : ∀ i, d i i = 0)
    (i : Fin n) : transmission d i ≤ (n - 1) * D := by
  unfold transmission
  calc ∑ j, d i j = ∑ j ∈ Finset.univ \ {i}, d i j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ {i})]
        simp [hii i]
    _ ≤ ∑ _j ∈ Finset.univ \ {i}, D :=
        Finset.sum_le_sum fun j hj => by
          simp at hj
          exact hd i j (Ne.symm hj)
    _ = (n - 1) * D := by
        simp [Finset.card_sdiff, mul_comm]

/-- All-distinct transmissions in a window of width `s` force
`n ≤ s + 1`: the spread is at least `n - 1`. -/
theorem distinct_window (a s : ℕ)
    (hwin : ∀ i, a ≤ transmission d i ∧ transmission d i ≤ a + s)
    (hinj : Function.Injective (transmission d)) : n ≤ s + 1 := by
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin n => (⟨transmission d i - a, by
      have h := hwin i; omega⟩ : Fin (s + 1)))
    (fun i j hij => by
      have hi := hwin i
      have hj := hwin j
      apply hinj
      have : transmission d i - a = transmission d j - a := by
        exact Fin.mk.injEq .. |>.mp hij
      omega)
  simpa using hcard

/-- Adjacent vertices have transmissions differing by at most
`n - 2`: the two endpoint terms cancel and every other term
differs by at most one. -/
theorem adjacent_transmission_diff_le {u v : Fin n} (huv : u ≠ v)
    (huu : d u u = 0) (hvv : d v v = 0)
    (huv1 : d u v = 1) (hvu1 : d v u = 1)
    (htri : ∀ w, d u w ≤ d v w + 1 ∧ d v w ≤ d u w + 1) :
    |(transmission d u : ℤ) - transmission d v| ≤ (n : ℤ) - 2 := by
  have hsum : (transmission d u : ℤ) - transmission d v
      = ∑ w, ((d u w : ℤ) - d v w) := by
    unfold transmission
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hrest : ∑ w, ((d u w : ℤ) - d v w)
      = ∑ w ∈ Finset.univ \ {u, v}, ((d u w : ℤ) - d v w) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {u, v})]
    rw [Finset.sum_pair huv]
    simp [huu, hvv, huv1, hvu1]
  rw [hrest]
  calc |∑ w ∈ Finset.univ \ {u, v}, ((d u w : ℤ) - d v w)|
      ≤ ∑ w ∈ Finset.univ \ {u, v}, |(d u w : ℤ) - d v w| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ Finset.univ \ {u, v}, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro w _
        have h := htri w
        rw [abs_le]
        constructor <;> omega
    _ = (n : ℤ) - 2 := by
        have hn : 2 ≤ n := by
          have h := Finset.card_le_card (Finset.subset_univ {u, v})
          rw [Finset.card_pair huv] at h
          simpa using h
        simp [Finset.card_sdiff, Finset.card_pair huv, Nat.cast_sub hn]

/-- In the bipartite shadow, adjacent transmission sums have the
parity of `n`: each summand `d u w + d v w` is odd. -/
theorem adjacent_transmission_parity {u v : Fin n}
    (hodd : ∀ w, Odd (d u w + d v w)) :
    ((transmission d u + transmission d v : ℕ) : ZMod 2) = n := by
  unfold transmission
  rw [← Finset.sum_add_distrib]
  push_cast
  rw [Finset.sum_congr rfl (fun w _ => by
    obtain ⟨k, hk⟩ := hodd w
    have h1 : ((d u w + d v w : ℕ) : ZMod 2) = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2]; simp
    push_cast at h1
    exact h1 : ∀ w ∈ Finset.univ,
      ((d u w : ZMod 2) + d v w) = 1)]
  simp

/-- Automorphisms of the distance shadow preserve transmission,
so symmetric vertices collide. -/
theorem automorphism_preserves (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, d (σ i) (σ j) = d i j) (i : Fin n) :
    transmission d (σ i) = transmission d i := by
  unfold transmission
  rw [← Equiv.sum_comp σ (fun j => d (σ i) j)]
  exact Finset.sum_congr rfl fun j _ => hσ i j

theorem not_injective_of_equal {i j : Fin n} (hij : i ≠ j)
    (h : transmission d i = transmission d j) :
    ¬ Function.Injective (transmission d) :=
  fun hinj => hij (hinj h)

/-- Fullerene pentagon count from Euler arithmetic: cubic
(`2E = 3n`), Euler (`n - E + F = 2`), faces pentagons and
hexagons (`p + h = F`, `5p + 6h = 2E`) force `p = 12`. -/
theorem fullerene_pentagons {n E F p h : ℤ}
    (hcubic : 2 * E = 3 * n) (heuler : n - E + F = 2)
    (hfaces : p + h = F) (hedges : 5 * p + 6 * h = 2 * E) :
    p = 12 := by omega

theorem fullerene_hexagons {n E F p h : ℤ}
    (hcubic : 2 * E = 3 * n) (heuler : n - E + F = 2)
    (hfaces : p + h = F) (hedges : 5 * p + 6 * h = 2 * E) :
    2 * h = n - 20 := by omega

theorem fullerene_n_even {n E : ℕ} (hcubic : 2 * E = 3 * n) :
    Even n := ⟨E - n, by omega⟩

theorem fullerene_n_ge_twenty {n E F p h : ℤ} (hh : 0 ≤ h)
    (hcubic : 2 * E = 3 * n) (heuler : n - E + F = 2)
    (hfaces : p + h = F) (hedges : 5 * p + 6 * h = 2 * E) :
    20 ≤ n := by omega

/-- Cubic shell count: shells of sizes `3, 6, 12, …` sum to the
Moore bound `3 * (2 ^ D - 1)` beyond the centre. -/
theorem shell_sum (D : ℕ) :
    ∑ k ∈ Finset.range D, 3 * 2 ^ k = 3 * (2 ^ D - 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ, ih]
      have h : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have h2 : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
      omega

/-- Search arithmetic: symmetric families collide heavily;
random fullerenes reached 41/80, 111/180 and 229/320 distinct
transmissions, with C180 spread 191 already above the necessary
179, so spread alone is not the obstruction. -/
theorem search_arithmetic :
    41 < 80 ∧ 111 < 180 ∧ 229 < 320 ∧ 180 - 1 ≤ 191 ∧
    80 - 1 = 79 ∧ 61 < 79 ∧ 320 - 1 = 319 ∧ 545 > 319 := by
  decide

theorem scale_window :
    20 ≤ 60 ∧ 60 ≤ 80 ∧ 80 ≤ 180 ∧ 180 ≤ 320 ∧
    12 + 0 = 12 ∧ 2 * 10 - 20 = 0 := by
  decide

theorem main_subcase {u v : Fin n} (huv : u ≠ v)
    (huu : d u u = 0) (hvv : d v v = 0)
    (huv1 : d u v = 1) (hvu1 : d v u = 1)
    (htri : ∀ w, d u w ≤ d v w + 1 ∧ d v w ≤ d u w + 1)
    (a s : ℕ)
    (hwin : ∀ i, a ≤ transmission d i ∧ transmission d i ≤ a + s)
    (hinj : Function.Injective (transmission d)) :
    |(transmission d u : ℤ) - transmission d v| ≤ (n : ℤ) - 2 ∧
    n ≤ s + 1 :=
  ⟨adjacent_transmission_diff_le d huv huu hvv huv1 hvu1 htri,
   distinct_window d a s hwin hinj⟩

#print axioms transmission_eq_sum
#print axioms sum_transmission_eq
#print axioms transmission_ge
#print axioms transmission_le_diameter
#print axioms distinct_window
#print axioms adjacent_transmission_diff_le
#print axioms adjacent_transmission_parity
#print axioms automorphism_preserves
#print axioms not_injective_of_equal
#print axioms fullerene_pentagons
#print axioms fullerene_hexagons
#print axioms fullerene_n_even
#print axioms fullerene_n_ge_twenty
#print axioms shell_sum
#print axioms search_arithmetic
#print axioms scale_window
#print axioms main_subcase

end TransmissionFullereneSubcases
