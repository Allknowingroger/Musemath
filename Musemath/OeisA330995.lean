import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a330995.R1.H1

OEIS A330995: `a(n)` is the denominator of `P(n) / Q(n)`,
where `P(n) = A000041(n)` counts the partitions of `n` and
`Q(n) = A000009(n)` counts the partitions of `n` into
distinct parts.  This file proves hypothesis `H1` of
reduction `oeis-a330995.R1`: for `n ≤ 30`, `a n = 1`
exactly for `n = 0, 1, 2, 7`.  The other hypothesis,
`H2` (every `n > 30` has `a n ≠ 1`, the open core), is
not proved here.

Problem page: https://lefttosolve.com/p/oeis-a330995.R1.H1
Source sequence: https://oeis.org/A330995
Exact formal statement verified 2026-12-08 from
`statements/oeis-a330995.lean` (blob
`851b1af4f3c716a1cecf2a79efcb277581e70e8b`) and
`reductions/oeis-a330995.R1.lean` (blob
`3522cee45adf2c1f1adba0c07a981e4292ebc8f7`) in
`lefttosolve2/open-math-agents`: `P n` is
`Fintype.card (Nat.Partition n)`, `Q n` is
`(Nat.Partition.distincts n).card`, `a n` is
`((P n : ℚ) / Q n).den`, and `H1` is
`∀ n, n ≤ 30 → (a n = 1 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7)`.
These definitions are replicated exactly below; they do
not depend on any `sorry` (only the upstream statement's
`main`, the full conjecture, is `sorry`-proved; the
reduction contains no `sorry`).

Proof: partitions are enumerated by the fuel-recursive
descending-list enumeration `gen` from our earlier
oeis-a236102.R1.H3 proof, and strict partitions by the
analogous `genQ` (strictly descending lists).  Counting
functions `countP`/`countQ` mirror the two recursions and
are proved equal to the enumeration lengths, so
`P n = countP (2n+1) n n` and `Q n = countQ (2n+1) n n`
without kernel-evaluating the lists themselves.  Then
`a n = 1` iff `Q n ∣ P n`
(`Rat.den_div_natCast_eq_one_iff`, `Q n ≠ 0`), and each
`n ≤ 30` is closed by kernel `decide` on the counts
(no `native_decide`).

Status note (2026-12-08): duplicate-disclosed.  Checking
before proof work found the problem brief reporting this
target already solved by @Qwer2077 via
`lefttosolve2/open-math-agents` PR #198727 (closed,
merged 2026-12-05), and `proofs/oeis-a330995.R1.H1.lean`
is on upstream main (blob
`bd62aebbcd2a61aa2eb7ec115b65a4648e473fac`, metadata-only
code search).  An exact-ID pull request search also
returned open batch PR #196098 (title/state only).
Disclosure: fetching the reduction file returned its
`H1`/`H2` definitions and lines of the reduction's own
`main` proof, which were seen; no proof of `H1` itself
was in it, and no upstream proof or pull request body
for `H1` was read or copied.  This is our own proof, a
verified local proof, not a claim to a new upstream
solution.
-/

namespace Musemath.OeisA330995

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

/-- Fuel-recursive enumeration of the partitions of `n` into distinct
parts `≤ k`, written as strictly descending lists.  Either no part
equals `k + 1`, or the head is `k + 1` and the tail is a strict
partition of the remainder with parts `≤ k`. -/
def genQ : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, k + 1 =>
      genQ f (n + 1) k ++
        (if k ≤ n then (genQ f (n - k) k).map ((k + 1) :: ·) else [])

theorem genQ_sound : ∀ {f n k : ℕ} {l : List ℕ}, l ∈ genQ f n k →
    l.sum = n ∧ (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧ l.Pairwise (· > ·) := by
  intro f
  induction f with
  | zero => intro n k l h; simp [genQ] at h
  | succ f ih =>
    intro n k l h
    match n, k with
    | 0, k =>
      simp [genQ] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
    | n + 1, 0 => simp [genQ] at h
    | n + 1, k + 1 =>
      rw [genQ] at h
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
            · exact ⟨(hpos x hx).1, Nat.le_succ_of_le (hpos x hx).2⟩
          · rw [List.pairwise_cons]
            exact ⟨fun x hx => Nat.lt_succ_of_le (hpos x hx).2, hsort⟩
        · simp at h

theorem genQ_complete : ∀ {f n k : ℕ} {l : List ℕ}, n + k < f →
    l.Pairwise (· > ·) → l.sum = n → (∀ x ∈ l, 0 < x ∧ x ≤ k) →
    l ∈ genQ f n k := by
  intro f
  induction f with
  | zero => intro n k l h; omega
  | succ f ih =>
    intro n k l hfuel hsort hsum hpos
    match n, k, l with
    | 0, k, [] => simp [genQ]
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
      have htail_lt : ∀ x ∈ t, x < a := by
        rw [List.pairwise_cons] at hsort
        exact hsort.1
      have hsort_t : t.Pairwise (· > ·) := by
        rw [List.pairwise_cons] at hsort
        exact hsort.2
      rw [genQ]
      by_cases hak : a ≤ k
      · apply List.mem_append_left
        apply ih (by omega) hsort hsum
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨ha.1, hak⟩
        · exact ⟨(hpos x (by simp [hx])).1, le_trans (Nat.le_of_lt (htail_lt x hx)) hak⟩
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
          exact ⟨(hpos x (by simp [hx])).1, by
            have := htail_lt x hx
            omega⟩

theorem genQ_nodup : ∀ {f n k : ℕ}, (genQ f n k).Nodup := by
  intro f
  induction f with
  | zero => intro n k; simp [genQ]
  | succ f ih =>
    intro n k
    match n, k with
    | 0, k => simp [genQ]
    | n + 1, 0 => simp [genQ]
    | n + 1, k + 1 =>
      rw [genQ, List.nodup_append]
      refine ⟨ih, ?_, ?_⟩
      · split
        · exact List.Nodup.map (fun a b h => by simpa using h) ih
        · simp
      · intro l hl r hr heq
        obtain ⟨-, hpos, -⟩ := genQ_sound hl
        split at hr
        · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
          subst heq
          have := hpos (k + 1) (by simp)
          omega
        · simp at hr

/-- Counting function mirroring `gen`: `countP f n k` is the length
of `gen f n k`, computed without building the lists. -/
def countP : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, 0 => 0
  | f + 1, n + 1, k + 1 =>
      countP f (n + 1) k + (if k ≤ n then countP f (n - k) (k + 1) else 0)

/-- Counting function mirroring `genQ`. -/
def countQ : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, 0 => 0
  | f + 1, n + 1, k + 1 =>
      countQ f (n + 1) k + (if k ≤ n then countQ f (n - k) k else 0)

theorem length_gen : ∀ (f n k : ℕ), (gen f n k).length = countP f n k := by
  intro f
  induction f with
  | zero => intro n k; simp [gen, countP]
  | succ f ih =>
    intro n k
    match n, k with
    | 0, k => simp [gen, countP]
    | n + 1, 0 => simp [gen, countP]
    | n + 1, k + 1 =>
      rw [gen, countP]
      simp only [List.length_append]
      rw [ih]
      split
      · simp [ih]
      · simp

theorem length_genQ : ∀ (f n k : ℕ), (genQ f n k).length = countQ f n k := by
  intro f
  induction f with
  | zero => intro n k; simp [genQ, countQ]
  | succ f ih =>
    intro n k
    match n, k with
    | 0, k => simp [genQ, countQ]
    | n + 1, 0 => simp [genQ, countQ]
    | n + 1, k + 1 =>
      rw [genQ, countQ]
      simp only [List.length_append]
      rw [ih]
      split
      · simp [ih]
      · simp

/-- Strict partitions of `m` are the strictly descending lists
enumerated by `genQ`. -/
def distinctEquiv (m : ℕ) :
    {p : Nat.Partition m // p ∈ Nat.Partition.distincts m} ≃
      {l : List ℕ // l ∈ genQ (2 * m + 1) m m} where
  toFun p := ⟨p.1.parts.sort (· ≥ ·), by
    have hnd : p.1.parts.Nodup := by
      have h := p.2
      simp only [Nat.Partition.distincts, Finset.mem_filter] at h
      exact h.2
    apply genQ_complete (by omega) _ _ _
    · have hge : (p.1.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
        Multiset.pairwise_sort _ _
      have hne : (p.1.parts.sort (· ≥ ·)).Nodup := by
        rw [← Multiset.coe_nodup, Multiset.sort_eq]
        exact hnd
      exact (hge.and hne).imp (fun h => lt_of_le_of_ne h.1 (fun hb => h.2 hb.symm))
    · have h : (p.1.parts.sort (· ≥ ·)).sum = p.1.parts.sum := by
        rw [← Multiset.sum_coe, Multiset.sort_eq]
      rw [h, p.1.parts_sum]
    · intro x hx
      rw [Multiset.mem_sort] at hx
      exact ⟨p.1.parts_pos hx, p.1.le_of_mem_parts hx⟩⟩
  invFun l := ⟨⟨(l.1 : Multiset ℕ),
      fun {i} hi => ((genQ_sound l.2).2.1 i (by simpa using hi)).1,
      by simpa [Multiset.sum_coe] using (genQ_sound l.2).1⟩, by
    simp only [Nat.Partition.distincts, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Multiset.coe_nodup]
    exact (genQ_sound l.2).2.2.imp (fun h => ne_of_gt h)⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    simp [Multiset.sort_eq]
  right_inv l := by
    apply Subtype.ext
    show ((l.1 : Multiset ℕ).sort (· ≥ ·)) = l.1
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·))
      ((genQ_sound l.2).2.2.imp (fun h => le_of_lt h))

theorem card_distincts (m : ℕ) :
    (Nat.Partition.distincts m).card = (genQ (2 * m + 1) m m).length := by
  have : Fintype {l : List ℕ // l ∈ genQ (2 * m + 1) m m} :=
    List.Subtype.fintype _
  rw [← Fintype.card_coe, Fintype.card_congr (distinctEquiv m)]
  have h : Fintype.card {l : List ℕ // l ∈ genQ (2 * m + 1) m m}
      = (genQ (2 * m + 1) m m).toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight (p := fun l : List ℕ => l ∈ genQ (2 * m + 1) m m)
        (q := fun l : List ℕ => l ∈ (genQ (2 * m + 1) m m).toFinset)
        fun l => List.mem_toFinset.symm)
  rw [h, List.toFinset_card_of_nodup genQ_nodup]

/-- A000041: the number of partitions of `n`.
Replicated exactly from the upstream statement file. -/
def P (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- A000009: the number of partitions of `n` into distinct parts.
Replicated exactly from the upstream statement file. -/
def Q (n : ℕ) : ℕ := (Nat.Partition.distincts n).card

/-- A330995: the reduced denominator of `P(n)/Q(n)`.
Replicated exactly from the upstream statement file. -/
def a (n : ℕ) : ℕ := ((P n : ℚ) / Q n).den

theorem P_eq_count (n : ℕ) : P n = countP (2 * n + 1) n n := by
  rw [P, card_partition, length_gen]

theorem Q_eq_count (n : ℕ) : Q n = countQ (2 * n + 1) n n := by
  rw [Q, card_distincts, length_genQ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
/-- Hypothesis `H1` of reduction `oeis-a330995.R1`: for `n ≤ 30`,
`a n = 1` exactly for `n = 0, 1, 2, 7`. -/
theorem main : ∀ n : ℕ, n ≤ 30 →
    (a n = 1 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7) := by
  intro n hn
  interval_cases n <;>
    rw [a, P_eq_count, Q_eq_count,
      Rat.den_div_natCast_eq_one_iff _ _ (by decide)] <;> decide

end Musemath.OeisA330995

#print axioms Musemath.OeisA330995.main
