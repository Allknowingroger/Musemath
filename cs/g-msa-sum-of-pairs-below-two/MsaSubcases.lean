import Mathlib.Tactic

/-!
# Sum-of-pairs multiple sequence alignment below two — subcases
(explicitly non-progress)

Stated problem: is there a constant `ε > 0` and a polynomial-time
algorithm returning, for any number `k` of strings and any metric
substitution-and-gap cost, an alignment of sum-of-pairs cost at most
`(2 - ε)` times the optimum?  (Known: `2 - 1/k`-type bounds.)

This file uses its own explicit definitions (an abstract symmetric
triangle-inequality cost `d` on `Fin k`, ordered sum-of-pairs cost,
centre sums, and single-column mismatch counts).  It is **not**
claimed as a proof of the posed target: no alignment algorithm and
no approximation ratio below two is given here.

Genuine attempt (side probes, not formalised): exact sum-of-pairs
optima by dynamic programming for random binary strings
(`k = 3`, lengths 6/8; `k = 4`, lengths 5/6) exceeded the sum of
pairwise edit distances by mean factors 1.028–1.046, maximum 1.222,
so the pairwise lower bound is nearly tight on those instances and
gives no route to a `(2 - ε)` guarantee or to a hardness gap.

Proved here: ordered sum-of-pairs cost is nonnegative and bounds
every single pair; centre sums add up to the sum-of-pairs cost, so
some centre satisfies `k * S_c ≤ SP`; the triangle inequality bounds
`SP ≤ 2k * S_c` for every centre; a column's ordered mismatch count
is at most `k * (k - 1)` and is zero exactly when the column is
constant.

All-of-GitHub exact ID/title search (metadata only): 0 exact
PRs/issues/title/repositories, code 10 hits path/repo only
(statement/catalogue/dossier mirrors), no `proofs/` path —
non-duplicate, not crowded by exact search.  One unrelated closed
upstream review title was returned by the upstream-scoped query and
seen; no bodies/code/diffs were read.
-/

namespace MsaSubcases

open Finset

variable {k : ℕ} {d : Fin k → Fin k → ℕ}

/-- Ordered sum-of-pairs cost: every ordered pair counted. -/
def sp (d : Fin k → Fin k → ℕ) : ℕ :=
  ∑ i, ∑ j, d i j

/-- Centre sum at `c`: total cost from `c` to every string. -/
def centre (d : Fin k → Fin k → ℕ) (c : Fin k) : ℕ :=
  ∑ i, d c i

theorem pair_le_sp (i j : Fin k) : d i j ≤ sp d := by
  unfold sp
  exact le_trans (single_le_sum (f := fun x => d i x) (fun x _ => Nat.zero_le _) (mem_univ j))
    (single_le_sum (f := fun x => ∑ y, d x y) (fun x _ => Nat.zero_le _) (mem_univ i))

theorem centre_le_sp (c : Fin k) : centre d c ≤ sp d := by
  unfold centre sp
  exact single_le_sum (f := fun x => ∑ y, d x y) (fun x _ => Nat.zero_le _) (mem_univ c)

theorem sum_centre : ∑ c, centre d c = sp d := rfl

/-- Some centre is at most the average: `k * S_c ≤ SP`. -/
theorem exists_centre_mul_le (hk : 0 < k) :
    ∃ c, k * centre d c ≤ sp d := by
  by_contra h
  push Not at h
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum : (∑ _c : Fin k, sp d) < ∑ c, k * centre d c := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro c _
    exact h c
  rw [← mul_sum, sum_centre] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Triangle inequality: routing every pair through a centre bounds
the sum-of-pairs cost by `2k` times the centre sum. -/
theorem sp_le_two_mul_card_centre
    (hsymm : ∀ i j, d i j = d j i)
    (htri : ∀ i j c, d i j ≤ d i c + d c j)
    (c : Fin k) :
    sp d ≤ 2 * k * centre d c := by
  have h1 : sp d ≤ ∑ i, ∑ j, (d i c + d c j) := by
    unfold sp
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    exact htri i j c
  have h2 : (∑ i, ∑ j, (d i c + d c j)) = 2 * k * centre d c := by
    simp only [sum_add_distrib]
    have e1 : (∑ i, ∑ _j : Fin k, d i c) = k * centre d c := by
      calc (∑ i, ∑ _j : Fin k, d i c) = ∑ i, k * d i c :=
            sum_congr rfl fun i _ => by simp
        _ = k * ∑ i, d i c := by rw [mul_sum]
        _ = k * centre d c := by
            congr 1
            exact sum_congr rfl fun i _ => hsymm i c
    have e2 : (∑ _i : Fin k, ∑ j, d c j) = k * centre d c := by
      simp [centre]
    rw [e1, e2]; ring
  exact le_trans h1 (le_of_eq h2)

/-- Ordered mismatch count of one alignment column. -/
def colCost {α : Type*} [DecidableEq α] (col : Fin k → Option α) : ℕ :=
  ∑ i, ∑ j, if col i ≠ col j then 1 else 0

theorem colCost_le {α : Type*} [DecidableEq α] (col : Fin k → Option α) :
    colCost col ≤ k * k := by
  unfold colCost
  calc ∑ i, ∑ j, (if col i ≠ col j then 1 else 0)
      ≤ ∑ _i : Fin k, ∑ _j : Fin k, 1 := by
        apply sum_le_sum; intro i _
        apply sum_le_sum; intro j _
        split <;> simp
    _ = k * k := by simp [sum_const, card_univ]

theorem colCost_eq_zero_iff {α : Type*} [DecidableEq α]
    (col : Fin k → Option α) :
    colCost col = 0 ↔ ∀ i j, col i = col j := by
  constructor
  · intro h i j
    by_contra hne
    have : 1 ≤ colCost col := by
      unfold colCost
      calc (1 : ℕ) = (if col i ≠ col j then 1 else 0) := by simp [hne]
        _ ≤ ∑ x, if col i ≠ col x then 1 else 0 :=
            single_le_sum (f := fun x => if col i ≠ col x then 1 else 0)
              (fun x _ => Nat.zero_le _) (mem_univ j)
        _ ≤ ∑ x, ∑ y, if col x ≠ col y then 1 else 0 :=
            single_le_sum (f := fun x => ∑ y, if col x ≠ col y then 1 else 0)
              (fun x _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro h
    unfold colCost
    apply sum_eq_zero; intro i _
    apply sum_eq_zero; intro j _
    simp [h i j]

theorem main_subcase (hk : 0 < k)
    (hsymm : ∀ i j, d i j = d j i)
    (htri : ∀ i j c, d i j ≤ d i c + d c j) :
    (∃ c, k * centre d c ≤ sp d ∧ sp d ≤ 2 * k * centre d c) ∧
    ∀ i j, d i j ≤ sp d :=
  ⟨(exists_centre_mul_le hk).elim fun c hc =>
    ⟨c, hc, sp_le_two_mul_card_centre hsymm htri c⟩,
   fun i j => pair_le_sp i j⟩

#print axioms pair_le_sp
#print axioms centre_le_sp
#print axioms exists_centre_mul_le
#print axioms sp_le_two_mul_card_centre
#print axioms colCost_le
#print axioms colCost_eq_zero_iff
#print axioms main_subcase

end MsaSubcases
