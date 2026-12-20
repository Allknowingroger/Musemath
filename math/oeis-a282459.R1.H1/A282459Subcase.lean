import Mathlib.Tactic

/-!
# oeis-a282459.R1.H1 — explicitly non-progress subcases

Stated H1: for `52 < n`, if `m = 2 * n + 1` satisfies `m % 15 = 0`
and the restricted residue conditions modulo `7, 11, 13, 17, 19`
below, then there is `k > 0` with `2 ^ k < m` and `m - 2 ^ k > 1`
not prime.

This file does **not** prove H1 in full.  It proves:

* structural criteria: if `m % 11 ≠ 0` and `1035 < m`, or
  `m % 13 ≠ 0` and `4109 < m`, or `m % 19 ≠ 0` and
  `262163 < m` (under the H1 residue hypotheses), the conclusion
  holds, because `2` is primitive modulo `11`, `13` and `19`, so
  some small power `2 ^ k` is congruent to `m` modulo that prime
  and the difference is a proper multiple of it;
* the conclusion for `52 < n ≤ 20000` under the full hypotheses:
  only 40 such `n` exist in the range (kernel-checked Boolean
  coverage computation in ten chunks), each with an explicit
  witness `k`.

The remaining case (`m` divisible by `11`, `13` and `19`, large)
and the full H1 are untouched.  Standard definitions only.
Crowding unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).
-/

namespace A282459

/-- The H1 residue hypotheses on `m = 2 * n + 1`. -/
def Hyp (n : ℕ) : Prop :=
  (2 * n + 1) % 15 = 0 ∧
  ((2 * n + 1) % 7 = 0 ∨ (2 * n + 1) % 7 = 3) ∧
  ((2 * n + 1) % 11 = 0 ∨ (2 * n + 1) % 11 = 1 ∨
    (2 * n + 1) % 11 = 3 ∨ (2 * n + 1) % 11 = 6 ∨
    (2 * n + 1) % 11 = 7) ∧
  ((2 * n + 1) % 13 = 0 ∨ (2 * n + 1) % 13 = 1 ∨
    (2 * n + 1) % 13 = 5 ∨ (2 * n + 1) % 13 = 7 ∨
    (2 * n + 1) % 13 = 9 ∨ (2 * n + 1) % 13 = 10 ∨
    (2 * n + 1) % 13 = 11) ∧
  ((2 * n + 1) % 17 = 0 ∨ (2 * n + 1) % 17 = 1 ∨
    (2 * n + 1) % 17 = 3 ∨ (2 * n + 1) % 17 = 5 ∨
    (2 * n + 1) % 17 = 6 ∨ (2 * n + 1) % 17 = 7 ∨
    (2 * n + 1) % 17 = 9 ∨ (2 * n + 1) % 17 = 10 ∨
    (2 * n + 1) % 17 = 11 ∨ (2 * n + 1) % 17 = 12 ∨
    (2 * n + 1) % 17 = 14) ∧
  ((2 * n + 1) % 19 = 0 ∨ (2 * n + 1) % 19 = 1 ∨
    (2 * n + 1) % 19 = 3 ∨ (2 * n + 1) % 19 = 5 ∨
    (2 * n + 1) % 19 = 6 ∨ (2 * n + 1) % 19 = 7 ∨
    (2 * n + 1) % 19 = 9 ∨ (2 * n + 1) % 19 = 10 ∨
    (2 * n + 1) % 19 = 11 ∨ (2 * n + 1) % 19 = 12 ∨
    (2 * n + 1) % 19 = 14 ∨ (2 * n + 1) % 19 = 15 ∨
    (2 * n + 1) % 19 = 17 ∨ (2 * n + 1) % 19 = 18)

/-- The H1 conclusion for `n`. -/
def Concl (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧
    1 < 2 * n + 1 - 2 ^ k ∧ ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

lemma not_prime_of_dvd_lt {d x : ℕ} (hd : 1 < d) (hdx : d < x)
    (h : d ∣ x) : ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h with h1 | h2
  · omega
  · omega

/-- Generic criterion: if `2 ^ k ≡ 2 * n + 1 [MOD p]` with
`2 ^ k + p < 2 * n + 1`, the conclusion holds. -/
lemma criterion {p k n : ℕ} (hp : 1 < p) (hk : 0 < k)
    (hbound : 2 ^ k + p < 2 * n + 1)
    (hres : (2 * n + 1) % p = 2 ^ k % p) : Concl n := by
  refine ⟨k, hk, by omega, by omega, ?_⟩
  apply not_prime_of_dvd_lt hp (by omega)
  exact Nat.ModEq.dvd' (a := 2 ^ k) (b := 2 * n + 1) (n := p) hres.symm

theorem criterion_eleven {n : ℕ} (h : Hyp n)
    (hne : (2 * n + 1) % 11 ≠ 0) (hbound : 1035 < 2 * n + 1) :
    Concl n := by
  rcases h.2.2.1 with h0 | h1 | h3 | h6 | h7
  · exact absurd h0 hne
  · exact criterion (p := 11) (k := 10) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h1]; norm_num)
  · exact criterion (p := 11) (k := 8) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h3]; norm_num)
  · exact criterion (p := 11) (k := 9) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h6]; norm_num)
  · exact criterion (p := 11) (k := 7) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h7]; norm_num)

theorem criterion_thirteen {n : ℕ} (h : Hyp n)
    (hne : (2 * n + 1) % 13 ≠ 0) (hbound : 4109 < 2 * n + 1) :
    Concl n := by
  rcases h.2.2.2.1 with h0 | h1 | h5 | h7 | h9 | h10 | h11
  · exact absurd h0 hne
  · exact criterion (p := 13) (k := 12) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h1]; norm_num)
  · exact criterion (p := 13) (k := 9) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h5]; norm_num)
  · exact criterion (p := 13) (k := 11) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h7]; norm_num)
  · exact criterion (p := 13) (k := 8) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h9]; norm_num)
  · exact criterion (p := 13) (k := 10) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h10]; norm_num)
  · exact criterion (p := 13) (k := 7) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h11]; norm_num)

theorem criterion_nineteen {n : ℕ} (h : Hyp n)
    (hne : (2 * n + 1) % 19 ≠ 0) (hbound : 262163 < 2 * n + 1) :
    Concl n := by
  rcases h.2.2.2.2.2 with
    h0 | h1 | h3 | h5 | h6 | h7 | h9 | h10 | h11 | h12 | h14 |
    h15 | h17 | h18
  · exact absurd h0 hne
  · exact criterion (p := 19) (k := 18) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h1]; norm_num)
  · exact criterion (p := 19) (k := 13) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h3]; norm_num)
  · exact criterion (p := 19) (k := 16) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h5]; norm_num)
  · exact criterion (p := 19) (k := 14) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h6]; norm_num)
  · exact criterion (p := 19) (k := 6) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h7]; norm_num)
  · exact criterion (p := 19) (k := 8) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h9]; norm_num)
  · exact criterion (p := 19) (k := 17) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h10]; norm_num)
  · exact criterion (p := 19) (k := 12) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h11]; norm_num)
  · exact criterion (p := 19) (k := 15) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h12]; norm_num)
  · exact criterion (p := 19) (k := 7) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h14]; norm_num)
  · exact criterion (p := 19) (k := 11) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h15]; norm_num)
  · exact criterion (p := 19) (k := 10) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h17]; norm_num)
  · exact criterion (p := 19) (k := 9) (by norm_num) (by norm_num)
      (by norm_num; omega) (by rw [h18]; norm_num)

/-- Boolean form of the hypotheses, for the finite-range check. -/
def hypBool (n : ℕ) : Bool :=
  let m := 2 * n + 1
  (m % 15 == 0) &&
  (m % 7 == 0 || m % 7 == 3) &&
  (m % 11 == 0 || m % 11 == 1 || m % 11 == 3 || m % 11 == 6 ||
    m % 11 == 7) &&
  (m % 13 == 0 || m % 13 == 1 || m % 13 == 5 || m % 13 == 7 ||
    m % 13 == 9 || m % 13 == 10 || m % 13 == 11) &&
  (m % 17 == 0 || m % 17 == 1 || m % 17 == 3 || m % 17 == 5 ||
    m % 17 == 6 || m % 17 == 7 || m % 17 == 9 || m % 17 == 10 ||
    m % 17 == 11 || m % 17 == 12 || m % 17 == 14) &&
  (m % 19 == 0 || m % 19 == 1 || m % 19 == 3 || m % 19 == 5 ||
    m % 19 == 6 || m % 19 == 7 || m % 19 == 9 || m % 19 == 10 ||
    m % 19 == 11 || m % 19 == 12 || m % 19 == 14 || m % 19 == 15 ||
    m % 19 == 17 || m % 19 == 18)

lemma hypBool_of_hyp {n : ℕ} (h : Hyp n) : hypBool n = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold hypBool
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [h1]
  · rcases h2 with h | h <;> simp [h]
  · rcases h3 with h | h | h | h | h <;> simp [h]
  · rcases h4 with h | h | h | h | h | h | h <;> simp [h]
  · rcases h5 with h | h | h | h | h | h | h | h | h | h | h <;>
      simp [h]
  · rcases h6 with h | h | h | h | h | h | h | h | h | h | h |
      h | h | h <;> simp [h]

/-- Witness table `(n, k)` for the 40 values of `n` in
`52 < n ≤ 20000` satisfying the hypotheses. -/
def table : List (ℕ × ℕ) := [(232, 8), (1072, 9), (1732, 6), (1807, 2), (2227, 1), (2332, 2), (2992, 1), (4537, 1), (4777, 1), (5302, 1), (5512, 1), (6322, 1), (6427, 2), (7087, 2), (7582, 1), (8242, 1), (9157, 4), (9262, 4), (9922, 3), (10132, 1), (10417, 1), (11602, 6), (11782, 5), (12727, 2), (14407, 2), (14512, 5), (15067, 2), (15247, 3), (15592, 4), (16222, 3), (16747, 2), (16852, 2), (17062, 2), (17242, 2), (17977, 1), (18007, 7), (18397, 5), (19552, 2), (19687, 6), (19867, 2)]

set_option maxRecDepth 1000000 in
theorem coverage_0 :
    (List.range' 53 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_1 :
    (List.range' 2048 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_2 :
    (List.range' 4043 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_3 :
    (List.range' 6038 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_4 :
    (List.range' 8033 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_5 :
    (List.range' 10028 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_6 :
    (List.range' 12023 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_7 :
    (List.range' 14018 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_8 :
    (List.range' 16013 1995).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem coverage_9 :
    (List.range' 18008 1993).all
      (fun n => !hypBool n || table.any (fun e => e.1 == n)) =
      true := by
  decide +kernel

theorem finite_range {n : ℕ} (h52 : 52 < n) (h20000 : n ≤ 20000)
    (h : Hyp n) : Concl n := by
  have hn : table.any (fun e => e.1 == n) = true := by
    rcases (by omega : (53 ≤ n ∧ n < 2048) ∨ (2048 ≤ n ∧ n < 4043) ∨ (4043 ≤ n ∧ n < 6038) ∨ (6038 ≤ n ∧ n < 8033) ∨ (8033 ≤ n ∧ n < 10028) ∨ (10028 ≤ n ∧ n < 12023) ∨ (12023 ≤ n ∧ n < 14018) ∨ (14018 ≤ n ∧ n < 16013) ∨ (16013 ≤ n ∧ n < 18008) ∨ (18008 ≤ n ∧ n < 20001)) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · have hchunk := (List.all_eq_true.mp coverage_0) n (by
        rw [List.mem_range']
        exact ⟨n - 53, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_1) n (by
        rw [List.mem_range']
        exact ⟨n - 2048, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_2) n (by
        rw [List.mem_range']
        exact ⟨n - 4043, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_3) n (by
        rw [List.mem_range']
        exact ⟨n - 6038, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_4) n (by
        rw [List.mem_range']
        exact ⟨n - 8033, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_5) n (by
        rw [List.mem_range']
        exact ⟨n - 10028, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_6) n (by
        rw [List.mem_range']
        exact ⟨n - 12023, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_7) n (by
        rw [List.mem_range']
        exact ⟨n - 14018, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_8) n (by
        rw [List.mem_range']
        exact ⟨n - 16013, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
    · have hchunk := (List.all_eq_true.mp coverage_9) n (by
        rw [List.mem_range']
        exact ⟨n - 18008, by omega, by omega⟩)
      rw [hypBool_of_hyp h] at hchunk
      simpa using hchunk
  rw [List.any_eq_true] at hn
  obtain ⟨e, he_mem, heq⟩ := hn
  simp only [table, List.mem_cons,
    List.not_mem_nil, or_false] at he_mem
  rcases he_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨8, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨9, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨6, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨4, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨4, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨3, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨6, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨5, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨5, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨3, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨4, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨3, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨1, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨7, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨5, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨6, by norm_num⟩
  · simp only [beq_iff_eq] at heq; subst heq; exact ⟨2, by norm_num⟩

#print axioms criterion_eleven
#print axioms criterion_thirteen
#print axioms criterion_nineteen
#print axioms coverage_0
#print axioms coverage_9
#print axioms finite_range

end A282459
