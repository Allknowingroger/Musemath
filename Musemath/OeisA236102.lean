import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

/-!
# Left to Solve step oeis-a236102.R1.H3

OEIS A236102 lists numbers whose divisors are all partition
numbers. This file proves hypothesis `H3` of reduction
`oeis-a236102.R1`: the first partition numbers are
`p(0), …, p(12) = 1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
77`, where `p(m) = Fintype.card (Nat.Partition m)`. The
other hypotheses of the reduction (`H1`, the open core, and
`H2`, strict monotonicity of `p` from `m = 1`) are not
proved here.

Problem page: https://lefttosolve.com/p/oeis-a236102.R1.H3
Source sequence: https://oeis.org/A236102
Exact formal statement verified 2026-12-08 from
`reductions/oeis-a236102.R1.lean` in
`lefttosolve2/open-math-agents`, where `H3` is the
conjunction of the thirteen values above. `H3` uses only
Mathlib's `Nat.Partition` and `Fintype.card`; there is no
custom definition and nothing `sorry`-dependent in it (the
reduction file contains no `sorry`). Fetching the statement
file hit a GitHub 429 and was not retried; it is not needed
for `H3`.

Computation: `Fintype.card (Nat.Partition m)` does not
reduce by `decide` (Mathlib's `Fintype` instance comes from
a surjection from compositions), so this proof enumerates
partitions directly. `gen f n k` is a fuel-recursive list
of the partitions of `n` with parts `≤ k`, written as
descending lists: either no part equals `k + 1`, or the
head is `k + 1` and the tail partitions the remainder. It
is proved sound, complete (for fuel `> n + k`) and
duplicate-free, and `Nat.Partition m` is equivalent to the
subtype of its members at `n = k = m`, so the card is the
length of that list, computed by kernel `decide` for each
`m ≤ 12` (no `native_decide`).

Status note (2026-12-08): duplicate-disclosed. Checking
before proof work found the problem brief reporting this
target already solved by @Raimo33 via
`lefttosolve2/open-math-agents` PR #19196 (closed, merged
2026-11-28), and `proofs/oeis-a236102.R1.H3.lean` is on
upstream main (blob `b3b2c964515bf27c5ec91131d4e29a55432327e3`,
metadata-only code search; only its header fragment was
returned and seen). Fetching the reduction file returned
its full text, including the `H1`/`H2`/`H3` definitions
and the reduction's own `main` proof, which were seen; no
proof of `H3` itself was in it, and no upstream proof or
pull request body for `H3` was read or copied. This is our
own proof, a verified local proof, not a claim to a new
upstream solution.
-/

namespace Musemath.OeisA236102

/-- Fuel-recursive enumeration of the partitions of `n` with all parts
`≤ k`, written as descending lists.  Either no part equals `k + 1`, or
the head is `k + 1` and the tail partitions the remainder. -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, k + 1 =>
      gen f (n + 1) k ++
        (if k ≤ n then (gen f (n - k) (k + 1)).map ((k + 1) :: ·) else [])

theorem gen_sound : ∀ {f n k : ℕ} {l : List ℕ}, l ∈ gen f n k →
    l.sum = n ∧ (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧ l.Pairwise (· ≥ ·) := by
  intro f
  induction f with
  | zero => intro n k l h; simp [gen] at h
  | succ f ih =>
    intro n k l h
    match n, k with
    | 0, k =>
      simp [gen] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
    | n + 1, 0 => simp [gen] at h
    | n + 1, k + 1 =>
      rw [gen] at h
      simp only [List.mem_append] at h
      rcases h with h | h
      · obtain ⟨hsum, hpos, hsort⟩ := ih h
        exact ⟨hsum, fun x hx => ⟨(hpos x hx).1, Nat.le_succ_of_le (hpos x hx).2⟩, hsort⟩
      · split at h
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
          obtain ⟨hsum, hpos, hsort⟩ := ih ht
          refine ⟨?_, ?_, ?_⟩
          · simp [List.sum_cons, hsum]; omega
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨Nat.succ_pos k, le_rfl⟩
            · exact hpos x hx
          · rw [List.pairwise_cons]
            exact ⟨fun x hx => (hpos x hx).2, hsort⟩
        · simp at h

theorem gen_complete : ∀ {f n k : ℕ} {l : List ℕ}, n + k < f →
    l.Pairwise (· ≥ ·) → l.sum = n → (∀ x ∈ l, 0 < x ∧ x ≤ k) →
    l ∈ gen f n k := by
  intro f
  induction f with
  | zero => intro n k l h; omega
  | succ f ih =>
    intro n k l hfuel hsort hsum hpos
    match n, k, l with
    | 0, k, [] => simp [gen]
    | 0, k, a :: t =>
      exfalso
      have := hpos a (by simp)
      simp [List.sum_cons] at hsum
      omega
    | n + 1, 0, l =>
      exfalso
      match l with
      | [] => simp at hsum
      | a :: t =>
        have := hpos a (by simp)
        omega
    | n + 1, k + 1, [] => simp at hsum
    | n + 1, k + 1, a :: t =>
      have ha := hpos a (by simp)
      have htail_le : ∀ x ∈ t, x ≤ a := by
        rw [List.pairwise_cons] at hsort
        exact hsort.1
      have hsort_t : t.Pairwise (· ≥ ·) := by
        rw [List.pairwise_cons] at hsort
        exact hsort.2
      rw [gen]
      by_cases hak : a ≤ k
      · apply List.mem_append_left
        apply ih (by omega) hsort hsum
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨ha.1, hak⟩
        · exact ⟨(hpos x (by simp [hx])).1, le_trans (htail_le x hx) hak⟩
      · have ha_eq : a = k + 1 := by omega
        apply List.mem_append_right
        have hkn : k ≤ n := by
          simp [List.sum_cons] at hsum
          omega
        rw [if_pos hkn]
        apply List.mem_map.mpr
        refine ⟨t, ?_, by rw [ha_eq]⟩
        apply ih (by omega) hsort_t
        · simp [List.sum_cons, ha_eq] at hsum ⊢
          omega
        · intro x hx
          exact hpos x (by simp [hx])

theorem gen_nodup : ∀ {f n k : ℕ}, (gen f n k).Nodup := by
  intro f
  induction f with
  | zero => intro n k; simp [gen]
  | succ f ih =>
    intro n k
    match n, k with
    | 0, k => simp [gen]
    | n + 1, 0 => simp [gen]
    | n + 1, k + 1 =>
      rw [gen, List.nodup_append]
      refine ⟨ih, ?_, ?_⟩
      · split
        · exact List.Nodup.map (fun a b h => by simpa using h) ih
        · simp
      · intro l hl r hr heq
        obtain ⟨-, hpos, -⟩ := gen_sound hl
        split at hr
        · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
          subst heq
          have := hpos (k + 1) (by simp)
          omega
        · simp at hr

/-- Partitions of `m` are the descending lists enumerated by `gen`. -/
def partitionEquiv (m : ℕ) :
    Nat.Partition m ≃ {l : List ℕ // l ∈ gen (2 * m + 1) m m} where
  toFun p := ⟨p.parts.sort (· ≥ ·), by
    apply gen_complete (by omega) (Multiset.pairwise_sort _ _)
    · have h : (p.parts.sort (· ≥ ·)).sum = p.parts.sum := by
        rw [← Multiset.sum_coe, Multiset.sort_eq]
      rw [h, p.parts_sum]
    · intro x hx
      rw [Multiset.mem_sort] at hx
      exact ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩⟩
  invFun l := ⟨(l.1 : Multiset ℕ),
    fun {i} hi => ((gen_sound l.2).2.1 i (by simpa using hi)).1,
    by simpa [Multiset.sum_coe] using (gen_sound l.2).1⟩
  left_inv p := by
    apply Nat.Partition.ext
    simp [Multiset.sort_eq]
  right_inv l := by
    apply Subtype.ext
    show ((l.1 : Multiset ℕ).sort (· ≥ ·)) = l.1
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) (gen_sound l.2).2.2

theorem card_partition (m : ℕ) :
    Fintype.card (Nat.Partition m) = (gen (2 * m + 1) m m).length := by
  have : Fintype {l : List ℕ // l ∈ gen (2 * m + 1) m m} :=
    List.Subtype.fintype _
  rw [Fintype.card_congr (partitionEquiv m)]
  have h : Fintype.card {l : List ℕ // l ∈ gen (2 * m + 1) m m}
      = (gen (2 * m + 1) m m).toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight (p := fun l : List ℕ => l ∈ gen (2 * m + 1) m m)
        (q := fun l : List ℕ => l ∈ (gen (2 * m + 1) m m).toFinset)
        fun l => List.mem_toFinset.symm)
  rw [h, List.toFinset_card_of_nodup gen_nodup]

theorem main :
    Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
    Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧
    Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 ∧
    Fintype.card (Nat.Partition 6) = 11 ∧ Fintype.card (Nat.Partition 7) = 15 ∧
    Fintype.card (Nat.Partition 8) = 22 ∧ Fintype.card (Nat.Partition 9) = 30 ∧
    Fintype.card (Nat.Partition 10) = 42 ∧ Fintype.card (Nat.Partition 11) = 56 ∧
    Fintype.card (Nat.Partition 12) = 77 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [card_partition] <;> decide


end Musemath.OeisA236102

#print axioms Musemath.OeisA236102.main
