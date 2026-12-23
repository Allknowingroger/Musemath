import Mathlib.Tactic

/-!
# oeis-a329931.R2.H1.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `15 ≤ n`, there is a prime `p`
with `n ^ 3 - n < p < n ^ 3`.
Bounded audit found no elementary full proof
(prime-gap strength). Chosen under the user's
2026-12-23 easy-problem steer as a stored
fallback after four scout batches yielded no
easy candidate. Honestly non-progress subcases:

* conclusion for `15 ≤ n ≤ 50`, by a
  36-entry witness table in four chunks of 9, kernel-checked validity and
  coverage; primality by an own trial-division
  test (divisors `2..354`, soundness proved,
  adapted from my own earlier entry
  oeis-a308416.R1.H2);
* criterion: `n ^ 3 - 2` prime (for `2 < n`)
  gives the conclusion;
* necessary conditions: any witness prime is
  odd and exceeds `n ^ 2` for `2 ≤ n`.

`n > 50` outside the criterion and full H2
are untouched. Explicitly non-progress.
Definitions standard (`Nat.Prime`).
No `sorry`/`native_decide` (words in comment only).
maxRecDepth/maxHeartbeats and decide +kernel disclosed.
-/

namespace OeisA329931Sub

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 353)

theorem trialList_spec {n r : ℕ} {l : List ℕ}
    (h : trialList n l = true) (hsorted : l.Pairwise (· ≤ ·))
    (hr : r ∈ l) :
    n < r * r ∨ ¬ r ∣ n := by
  induction l with
  | nil => simp at hr
  | cons a as ih =>
    rw [List.pairwise_cons] at hsorted
    rw [trialList] at h
    by_cases hlt : n < a * a
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact Or.inl hlt
      · have har : a ≤ r := hsorted.1 r hr'
        left
        nlinarith
    · rw [if_neg hlt, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hr'
      · right
        have hmod : ¬ (n % r == 0) := by simpa using h.1
        simp only [beq_iff_eq] at hmod
        exact fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · exact ih h.2 hsorted.2 hr'

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 125000)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 354 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 353 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 353).Pairwise (· ≤ ·) := by decide
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Certificate entry `(n, p)`. -/
abbrev Entry := ℕ × ℕ

def entryOk : Entry → Bool
  | (n, p) =>
    isPrimeBool p &&
    decide (n ^ 3 - n < p ∧ p < n ^ 3 ∧ p ≤ 125000)

def allEntries (l : List Entry) : Bool := l.all entryOk

def table1 : List Entry :=
  [(15,3373),(16,4093),(17,4909),(18,5827),(19,6857),(20,7993),(21,9257),(22,10639),(23,12163)]

def table2 : List Entry :=
  [(24,13807),(25,15619),(26,17573),(27,19681),(28,21943),(29,24379),(30,26993),(31,29789),(32,32749)]

def table3 : List Entry :=
  [(33,35933),(34,39301),(35,42863),(36,46649),(37,50651),(38,54869),(39,59281),(40,63997),(41,68917)]

def table4 : List Entry :=
  [(42,74077),(43,79493),(44,85159),(45,91121),(46,97327),(47,103813),(48,110587),(49,117643),(50,124991)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
theorem table1_check : allEntries table1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table1_cov : table1.map (fun e => e.1) = List.range' 15 9 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
theorem table2_check : allEntries table2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table2_cov : table2.map (fun e => e.1) = List.range' 24 9 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
theorem table3_check : allEntries table3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table3_cov : table3.map (fun e => e.1) = List.range' 33 9 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
theorem table4_check : allEntries table4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table4_cov : table4.map (fun e => e.1) = List.range' 42 9 := by decide +kernel

theorem entryOk_of_mem {l : List Entry} {e : Entry}
    (hl : allEntries l = true) (he : e ∈ l) :
    entryOk e = true := by
  simp only [allEntries, List.all_eq_true] at hl
  exact hl e he

theorem conclusion_of_entryOk {e : Entry}
    (h : entryOk e = true) :
    ∃ p : ℕ, p.Prime ∧ e.1 ^ 3 - e.1 < p ∧ p < e.1 ^ 3 := by
  obtain ⟨n, p⟩ := e
  rw [entryOk] at h
  simp only [Bool.and_eq_true] at h
  have hlt := of_decide_eq_true h.2
  exact ⟨p, prime_of_isPrimeBool hlt.2.2 h.1, hlt.1, hlt.2.1⟩

theorem range_chunk {l : List Entry} {a m n : ℕ}
    (hcov : l.map (fun e => e.1) = List.range' a m)
    (hcheck : allEntries l = true)
    (h1 : a ≤ n) (h2 : n < a + m) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  have hmem : n ∈ l.map (fun e => e.1) := by
    rw [hcov]
    exact List.mem_range'.mpr ⟨n - a, by omega, by omega⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact conclusion_of_entryOk (entryOk_of_mem hcheck he)

theorem finite_range {n : ℕ} (h1 : 15 ≤ n) (h2 : n ≤ 50) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  by_cases h : n < 24
  · exact range_chunk table1_cov table1_check h1 h
  by_cases h' : n < 33
  · exact range_chunk table2_cov table2_check (by omega) h'
  by_cases h'' : n < 42
  · exact range_chunk table3_cov table3_check (by omega) h''
  · exact range_chunk table4_cov table4_check (by omega) (by omega)

theorem criterion {n : ℕ} (hn : 2 < n)
    (hp : (n ^ 3 - 2).Prime) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  have h1 : 27 ≤ n ^ 3 := by
    calc (27 : ℕ) = 3 ^ 3 := by norm_num
    _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  exact ⟨n ^ 3 - 2, hp, by omega, by omega⟩

theorem necessary_of_witness {n p : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (h1 : n ^ 3 - n < p) (h2 : p < n ^ 3) :
    Odd p ∧ n ^ 2 < p := by
  have hcube : 8 ≤ n ^ 3 := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
    _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have hsq : n < n ^ 2 := by nlinarith
  have h2cube : 2 * n ^ 2 ≤ n ^ 3 := by
    have h : n ^ 3 = n * n ^ 2 := by ring
    rw [h]
    exact Nat.mul_le_mul_right _ hn
  have hodd : Odd p := by
    apply hp.odd_of_ne_two
    intro hp2
    omega
  exact ⟨hodd, by omega⟩

theorem h2_subcase {n : ℕ} (h1 : 15 ≤ n) (h2 : n ≤ 50) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 :=
  finite_range h1 h2

end OeisA329931Sub

#print axioms OeisA329931Sub.finite_range
#print axioms OeisA329931Sub.criterion
#print axioms OeisA329931Sub.necessary_of_witness
#print axioms OeisA329931Sub.h2_subcase
#print axioms OeisA329931Sub.table1_check
#print axioms OeisA329931Sub.table1_cov
