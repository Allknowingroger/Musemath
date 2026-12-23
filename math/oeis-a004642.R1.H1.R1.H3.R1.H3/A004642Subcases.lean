import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# oeis-a004642.R1.H1.R1.H3.R1.H3 — subcases
# (explicitly non-progress)

Stated H3: for every `n > 15` with
`n % 39366` in the stated 32-residue list,
`0` is a base-3 digit of `2 ^ n`, i.e.
`0 ∈ Nat.digits 3 (2 ^ n)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (scout cap ~4 strict,
one batch, first easy candidate taken on
its dealt lease).  Honestly non-progress
subcases:

* conclusion for every `15 < n ≤ 39366`
  with `n % 39366` in the residue list, by
  a 32-entry table (all listed residues,
  the full first period), kernel-checked digit
  membership; coverage is analytic since
  `n < 39366` gives `n % 39366 = n`;
* digit-position criterion: if
  `3 ^ j ≤ 2 ^ n` and
  `(2 ^ n / 3 ^ j) % 3 = 0` then `0` is a
  base-3 digit of `2 ^ n`;
* necessary conditions: a zero digit
  occurs at some position `j` with
  `3 ^ j ≤ 2 ^ n` and
  `(2 ^ n / 3 ^ j) % 3 = 0`.

`n > 39366` outside the criterion and the
full H3 are untouched.  Explicitly
non-progress.  Definitions are standard
(`Nat.digits`).  Digit machinery adapted
from my own earlier entry
oeis-a245852.R1.H1 (entry 298), disclosed.
No `sorry`/`native_decide` (words in this
comment only).  Raised `maxRecDepth` and
`decide +kernel` are disclosed below.
-/

namespace OeisA004642

def residues : List ℕ :=
  [2452, 3910, 6826, 12658, 15574, 30154, 33070, 38902, 1012, 6844, 9760, 11218, 14134, 19966, 22882, 37462, 2480, 3938, 24350, 25808, 28724, 30182, 37472, 38930, 2494, 8326, 11242, 15616, 24364, 25822, 34570, 38944]

def table1 : List ℕ :=
  [1012, 2452, 2480, 2494, 3910, 3938, 6826, 6844, 8326, 9760, 11218, 11242, 12658, 14134, 15574, 15616, 19966, 22882, 24350, 24364, 25808, 25822, 28724, 30154, 30182, 33070, 34570, 37462, 37472, 38902, 38930, 38944]

set_option maxRecDepth 1000000 in
theorem table1_check :
    table1.all (fun n =>
      decide (0 ∈ Nat.digits 3 (2 ^ n))) = true := by
  decide +kernel

theorem mem_table {n : ℕ} (hn : n ∈ table1) :
    0 ∈ Nat.digits 3 (2 ^ n) := by
  have h := (List.all_eq_true.mp table1_check) n hn
  simpa using h

theorem finite_range (n : ℕ) (hn : 15 < n)
    (hn2 : n ≤ 39366) (hres : n % 39366 ∈ residues) :
    0 ∈ Nat.digits 3 (2 ^ n) := by
  have hne : n ≠ 39366 := by
    rintro rfl
    simp [residues] at hres
  have hlt : n < 39366 := lt_of_le_of_ne hn2 hne
  have hmod : n % 39366 = n :=
    Nat.mod_eq_of_lt hlt
  rw [hmod] at hres
  have hcov : ∀ r ∈ residues, r ≤ 39366 → r ∈ table1 := by
    decide
  exact mem_table (hcov n hres hn2)

theorem criterion_position {n j : ℕ}
    (hpow : 3 ^ j ≤ 2 ^ n)
    (hmod : (2 ^ n / 3 ^ j) % 3 = 0) :
    0 ∈ Nat.digits 3 (2 ^ n) := by
  have hlen : j < (Nat.digits 3 (2 ^ n)).length :=
    (Nat.lt_digits_length_iff (by norm_num) _).mpr hpow
  have hget := @Nat.getD_digits (2 ^ n) j 3 (by norm_num)
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen] at hget
  simp only [Option.getD_some] at hget
  rw [hmod] at hget
  have h0 : (Nat.digits 3 (2 ^ n))[j]'hlen = 0 := hget
  rw [← h0]
  exact List.getElem_mem hlen

theorem necessary_of_mem {n : ℕ}
    (h : 0 ∈ Nat.digits 3 (2 ^ n)) :
    ∃ j : ℕ, 3 ^ j ≤ 2 ^ n ∧
      (2 ^ n / 3 ^ j) % 3 = 0 := by
  obtain ⟨j, hjlen, hj⟩ := List.mem_iff_getElem.mp h
  refine ⟨j, ?_, ?_⟩
  · exact (Nat.lt_digits_length_iff (by norm_num) _).mp hjlen
  · have hget := @Nat.getD_digits (2 ^ n) j 3 (by norm_num)
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjlen] at hget
    simp only [Option.getD_some] at hget
    rw [hj] at hget
    exact hget.symm

theorem h3_subcase (n : ℕ) (hn : 15 < n)
    (hn2 : n ≤ 39366)
    (hres : n % 39366 ∈ [2452, 3910, 6826, 12658, 15574, 30154, 33070, 38902, 1012, 6844, 9760, 11218, 14134, 19966, 22882, 37462, 2480, 3938, 24350, 25808, 28724, 30182, 37472, 38930, 2494, 8326, 11242, 15616, 24364, 25822, 34570, 38944]) :
    0 ∈ Nat.digits 3 (2 ^ n) :=
  finite_range n hn hn2 hres

end OeisA004642

#print axioms OeisA004642.finite_range
#print axioms OeisA004642.criterion_position
#print axioms OeisA004642.necessary_of_mem
#print axioms OeisA004642.h3_subcase
#print axioms OeisA004642.table1_check
