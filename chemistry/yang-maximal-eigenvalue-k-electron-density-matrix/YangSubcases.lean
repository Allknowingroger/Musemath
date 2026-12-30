import Mathlib.Tactic

/-!
# Yang bound for K-electron density matrices: subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`yang-maximal-eigenvalue-k-electron-density-matrix`.  These are
elementary subcases only: an abstract nonnegative eigenvalue family
with a prescribed trace (the shadow of a `K`-electron reduced
density matrix, whose trace is `Nat.choose N K` in the usual
normalisation), counting/Markov bounds on large eigenvalues,
uniqueness of a majority eigenvalue, a Gram-matrix
Cauchy--Schwarz shadow, a Rayleigh-quotient bound, the
subset-counting identity behind partial traces, and exact trace
arithmetic for the smallest open cases named in the catalogue
`(K, N, M) = (5,10,16), (5,12,16), (7,12,16), (6,12,18)`.
They do not prove Yang's bound for any new case (catalogue known:
Yang proved `K = 2`; December 2026 preprints prove `K = 3` and
`K = 4` at every size, every `K` when `M ≤ 14`, `N ≤ 8` or
`M = N + 2`, and every fixed `K` for large `N - K` and `M - N`).
-/

namespace YangSubcases

open Finset

/-- Abstract eigenvalue family of a density matrix: finitely many
nonnegative eigenvalues with prescribed trace. -/
structure EigFam (m : ℕ) where
  lam : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ lam i

namespace EigFam

variable {m : ℕ} (E : EigFam m)

/-- The trace: sum of the eigenvalues. -/
def trace : ℝ := ∑ i, E.lam i

theorem trace_nonneg : 0 ≤ E.trace :=
  Finset.sum_nonneg fun i _ => E.nonneg i

/-- Every eigenvalue is at most the trace (the trivial bound that
Yang's bound improves). -/
theorem lam_le_trace (i : Fin m) : E.lam i ≤ E.trace :=
  Finset.single_le_sum (fun j _ => E.nonneg j) (Finset.mem_univ i)

/-- If every eigenvalue is at most `B`, the trace is at most `m * B`. -/
theorem trace_le_card_mul {B : ℝ} (hB : ∀ i, E.lam i ≤ B) :
    E.trace ≤ m * B := by
  calc E.trace ≤ ∑ _i : Fin m, B :=
        Finset.sum_le_sum fun i _ => hB i
    _ = m * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Some eigenvalue is at least the average `trace / m`. -/
theorem exists_average_le (hm : 0 < m) :
    ∃ i, E.trace / m ≤ E.lam i := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hsum : E.trace < ∑ _i : Fin m, (E.trace / m) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
      ⟨⟨0, hm⟩⟩) fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp at hsum
  linarith [E.trace_nonneg]

/-- Counting bound: the number of eigenvalues strictly above `t > 0`
times `t` is below the trace (Markov shadow).  In particular at
most `trace / t` eigenvalues can exceed `t`. -/
theorem card_gt_mul_lt_trace {t : ℝ} (_ht : 0 < t)
    (hne : (Finset.univ.filter fun i => t < E.lam i).Nonempty) :
    ((Finset.univ.filter fun i => t < E.lam i).card : ℝ) * t
      < E.trace := by
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => t < E.lam i), t
      < ∑ i ∈ Finset.univ.filter (fun i => t < E.lam i), E.lam i :=
    Finset.sum_lt_sum (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
      (by obtain ⟨i, hi⟩ := hne
          exact ⟨i, hi, (Finset.mem_filter.mp hi).2⟩)
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => t < E.lam i), E.lam i
      ≤ E.trace :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => E.nonneg i)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- A majority eigenvalue (more than half the trace) is unique:
no other eigenvalue reaches it. -/
theorem majority_unique {i j : Fin m} (hij : i ≠ j)
    (hi : E.trace / 2 < E.lam i) : E.lam j < E.lam i := by
  have hpair : E.lam i + E.lam j ≤ E.trace := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({i, j} : Finset (Fin m))) (Finset.subset_univ _)
      (fun k _ _ => E.nonneg k)
    rwa [Finset.sum_pair hij] at h
  linarith

/-- The rest of the spectrum sums to less than a majority
eigenvalue. -/
theorem rest_lt_majority {i : Fin m} (hi : E.trace / 2 < E.lam i) :
    E.trace - E.lam i < E.lam i := by linarith

/-- Condensation fraction shadow: an eigenvalue is at most the
whole trace, so its fraction of the trace is at most one when the
trace is positive. -/
theorem lam_div_trace_le_one {i : Fin m} (hT : 0 < E.trace) :
    E.lam i / E.trace ≤ 1 := by
  rw [div_le_one hT]
  exact E.lam_le_trace i

/-- Rayleigh-quotient shadow: for weights with `∑ x i ^ 2 = 1`, the
weighted average of the eigenvalues lies between `0` and any
uniform eigenvalue bound `B`. -/
theorem rayleigh_mem {B : ℝ} (hB : ∀ i, E.lam i ≤ B)
    {x : Fin m → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    0 ≤ ∑ i, E.lam i * x i ^ 2 ∧ ∑ i, E.lam i * x i ^ 2 ≤ B := by
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (E.nonneg i) (sq_nonneg _)
  · calc ∑ i, E.lam i * x i ^ 2 ≤ ∑ i, B * x i ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)
      _ = B := by rw [← Finset.mul_sum, hx, mul_one]

end EigFam

/-- Slater-determinant shadow: `Nat.choose N K` eigenvalues all
equal to `1` have trace `Nat.choose N K` and maximum `1`, so no
condensation above one occurs for a single determinant. -/
theorem slater_trace (N K : ℕ) :
    (∑ _i : Fin (Nat.choose N K), (1 : ℝ)) = Nat.choose N K := by
  simp

/-- Gram-matrix shadow of `Γ = VᵀV`: the off-diagonal entry is
bounded by the diagonal entries (Cauchy--Schwarz), in squared
form.  Here `v` and `w` are two columns of `V`. -/
theorem gram_cauchy_schwarz {r : ℕ} (v w : Fin r → ℝ) :
    (∑ i, v i * w i) ^ 2
      ≤ (∑ i, v i ^ 2) * (∑ i, w i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simpa [sq] using h

/-- Gram diagonal entries are nonnegative, and the Gram trace is
the total squared mass. -/
theorem gram_trace_nonneg {r s : ℕ} (V : Fin r → Fin s → ℝ) :
    0 ≤ ∑ j, ∑ i, V i j ^ 2 :=
  Finset.sum_nonneg fun _j _ =>
    Finset.sum_nonneg fun _i _ => sq_nonneg _

/-- Subset-counting identity behind partial traces: choosing an
`N`-subset of an `M`-set and then a `K`-subset of it equals
choosing a `K`-subset and then the remaining `N - K` elements
from the other `M - K`. -/
theorem partial_trace_count {K N M : ℕ} (hK : K ≤ N) (_hN : N ≤ M) :
    Nat.choose M N * Nat.choose N K
      = Nat.choose M K * Nat.choose (M - K) (N - K) :=
  Nat.choose_mul hK

/-- Trace symmetry `K ↔ N - K` (particle--hole shadow). -/
theorem trace_symm {K N : ℕ} (hK : K ≤ N) :
    Nat.choose N K = Nat.choose N (N - K) :=
  (Nat.choose_symm hK).symm

/-- Two-electron trace: `2 * C(N,2) = N * (N - 1)`. -/
theorem two_mul_choose_two (N : ℕ) :
    2 * Nat.choose N 2 = N * (N - 1) := by
  rw [Nat.choose_two_right]
  cases N with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    have h : 2 ∣ (n + 1) * n := by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
    omega

/-- Exact traces for the smallest open cases named in the
catalogue, `(K, N, M) = (5,10,16), (5,12,16), (7,12,16),
(6,12,18)`, with the numbers of `K`-subsets of the `M` orbitals. -/
theorem open_case_traces :
    Nat.choose 10 5 = 252 ∧ Nat.choose 12 5 = 792
      ∧ Nat.choose 12 7 = 792 ∧ Nat.choose 12 6 = 924
      ∧ Nat.choose 16 5 = 4368 ∧ Nat.choose 16 7 = 11440
      ∧ Nat.choose 18 6 = 18564 := by
  decide

/-- Scale arithmetic: the average eigenvalue in the `(5,10,16)`
case is below `1/17` of the trace scale, i.e. `17 * 252 < 4368`,
so a Yang-type bound must come from structure, not averaging. -/
theorem scale_window : 17 * 252 < 4368 ∧ (252 : ℝ) / 4368 < 1 / 17 := by
  constructor <;> norm_num

/-- Main subcase: trivial bound, average bound, counting bound and
majority uniqueness for an abstract eigenvalue family, plus the
exact open-case trace arithmetic.  Explicitly non-progress: no
Yang bound for any new case is proved. -/
theorem main_subcase {m : ℕ} (E : EigFam m) (hm : 0 < m)
    {t : ℝ} (ht : 0 < t)
    (hne : (Finset.univ.filter fun i => t < E.lam i).Nonempty) :
    (∀ i, E.lam i ≤ E.trace)
      ∧ (∃ i, E.trace / m ≤ E.lam i)
      ∧ ((Finset.univ.filter fun i => t < E.lam i).card : ℝ) * t
          < E.trace
      ∧ Nat.choose 10 5 = 252 ∧ Nat.choose 16 5 = 4368 :=
  ⟨E.lam_le_trace, E.exists_average_le hm,
   E.card_gt_mul_lt_trace ht hne, by decide, by decide⟩

#print axioms EigFam.trace_nonneg
#print axioms EigFam.lam_le_trace
#print axioms EigFam.trace_le_card_mul
#print axioms EigFam.exists_average_le
#print axioms EigFam.card_gt_mul_lt_trace
#print axioms EigFam.majority_unique
#print axioms EigFam.rest_lt_majority
#print axioms EigFam.lam_div_trace_le_one
#print axioms EigFam.rayleigh_mem
#print axioms slater_trace
#print axioms gram_cauchy_schwarz
#print axioms gram_trace_nonneg
#print axioms partial_trace_count
#print axioms trace_symm
#print axioms two_mul_choose_two
#print axioms open_case_traces
#print axioms scale_window
#print axioms main_subcase

end YangSubcases
