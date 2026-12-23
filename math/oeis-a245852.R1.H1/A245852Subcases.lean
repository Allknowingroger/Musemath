import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# oeis-a245852.R1.H1 — subcases
# (explicitly non-progress)

Stated H1: for every `k > 27` with `k % 500`
in the stated residue list, `0` is a decimal
digit of `8 ^ k`, i.e.
`0 ∈ Nat.digits 10 (8 ^ k)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch b,
taken on its dealt lease).  Honestly
non-progress subcases:

* conclusion for every `27 < k ≤ 1000` with
  `k % 500` in the residue list, by a 162-entry
  table of the relevant `k` in two chunks of
  81, kernel-checked digit membership and
  coverage over `k ≤ 1000`;
* digit-position criterion: if `10 ^ j ≤ 8 ^ k`
  and `(8 ^ k / 10 ^ j) % 10 = 0` then `0` is a
  decimal digit of `8 ^ k`;
* necessary conditions: a zero digit occurs at
  some position `j` with `10 ^ j ≤ 8 ^ k` and
  `(8 ^ k / 10 ^ j) % 10 = 0`.

`k > 1000` outside the criterion and the full
H1 are untouched.  Explicitly non-progress.
Definitions are standard (`Nat.digits`).
No `sorry`/`native_decide` (words in this
comment only).  Raised `maxRecDepth` and
`decide +kernel` are disclosed below.
-/

namespace OeisA245852

def residues : List ℕ :=
  [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25,
    26, 27, 28, 30, 31, 33, 36, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52,
    53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 75, 76,
    77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97,
    98, 99, 100, 103, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116,
    117, 118, 119, 120, 122, 123, 124]

def table1 : List ℕ :=
  [28, 30, 31, 33, 36, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 56,
    57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79,
    80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97, 98, 99, 100,
    103, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118,
    119, 120, 122, 123, 124, 500, 505, 506, 507, 508, 509, 510, 511,
    512, 513, 515]

def table2 : List ℕ :=
  [517, 518, 519, 520, 522, 523, 524, 525, 526, 527, 528, 530, 531, 533,
    536, 540, 542, 543, 544, 545, 547, 549, 550, 551, 552, 553, 555,
    556, 557, 558, 560, 562, 563, 564, 565, 566, 567, 569, 571, 572,
    575, 576, 577, 578, 579, 580, 582, 583, 584, 585, 586, 587, 588,
    589, 590, 591, 592, 595, 597, 598, 599, 600, 603, 605, 606, 607,
    608, 609, 610, 612, 613, 615, 616, 617, 618, 619, 620, 622, 623,
    624, 1000]

set_option maxRecDepth 1000000 in
theorem table1_check :
    table1.all (fun k =>
      decide (0 ∈ Nat.digits 10 (8 ^ k))) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_check :
    table2.all (fun k =>
      decide (0 ∈ Nat.digits 10 (8 ^ k))) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table_cov :
    (List.range 1001).all (fun k =>
      decide (27 < k → k % 500 ∈ residues →
        k ∈ table1 ++ table2)) = true := by
  decide +kernel

theorem mem_table {k : ℕ}
    (hk : k ∈ table1 ++ table2) :
    0 ∈ Nat.digits 10 (8 ^ k) := by
  rw [List.mem_append] at hk
  rcases hk with hk | hk
  · have h := (List.all_eq_true.mp table1_check) k hk
    simpa using h
  · have h := (List.all_eq_true.mp table2_check) k hk
    simpa using h

theorem finite_range (k : ℕ) (hk : 27 < k)
    (hk2 : k ≤ 1000) (hres : k % 500 ∈ residues) :
    0 ∈ Nat.digits 10 (8 ^ k) := by
  have hcov := (List.all_eq_true.mp table_cov) k
    (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hcov
  exact mem_table (hcov hk hres)

theorem criterion_position {k j : ℕ}
    (hpow : 10 ^ j ≤ 8 ^ k)
    (hmod : (8 ^ k / 10 ^ j) % 10 = 0) :
    0 ∈ Nat.digits 10 (8 ^ k) := by
  have hlen : j < (Nat.digits 10 (8 ^ k)).length :=
    (Nat.lt_digits_length_iff (by norm_num) _).mpr hpow
  have hget := @Nat.getD_digits (8 ^ k) j 10 (by norm_num)
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen] at hget
  simp only [Option.getD_some] at hget
  rw [hmod] at hget
  have : (Nat.digits 10 (8 ^ k))[j]'hlen = 0 := hget
  rw [← this]
  exact List.getElem_mem hlen

theorem necessary_of_mem {k : ℕ}
    (h : 0 ∈ Nat.digits 10 (8 ^ k)) :
    ∃ j : ℕ, 10 ^ j ≤ 8 ^ k ∧
      (8 ^ k / 10 ^ j) % 10 = 0 := by
  obtain ⟨j, hjlen, hj⟩ := List.mem_iff_getElem.mp h
  refine ⟨j, ?_, ?_⟩
  · exact (Nat.lt_digits_length_iff (by norm_num) _).mp hjlen
  · have hget := @Nat.getD_digits (8 ^ k) j 10 (by norm_num)
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjlen] at hget
    simp only [Option.getD_some] at hget
    rw [hj] at hget
    exact hget.symm

theorem h1_subcase (k : ℕ) (hk : 27 < k)
    (hk2 : k ≤ 1000)
    (hres : k % 500 ∈ [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 36, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97, 98, 99, 100, 103, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124]) :
    0 ∈ Nat.digits 10 (8 ^ k) :=
  finite_range k hk hk2 hres

end OeisA245852

#print axioms OeisA245852.finite_range
#print axioms OeisA245852.criterion_position
#print axioms OeisA245852.necessary_of_mem
#print axioms OeisA245852.h1_subcase
#print axioms OeisA245852.table1_check
#print axioms OeisA245852.table2_check
#print axioms OeisA245852.table_cov
