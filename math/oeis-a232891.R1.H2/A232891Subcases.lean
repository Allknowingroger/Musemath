import Mathlib.Tactic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# oeis-a232891.R1.H2 — subcases (explicitly non-progress)

Stated step H2: for `n > 0` and prime `q ≠ 2`,
`n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q`.
Bounded audit found no elementary full proof.
Honestly non-progress subcases, chosen under an
easy-problem steer (modest scope, fast compile):

* the conclusion for every `1 ≤ n ≤ 200`, by a
  certified list of the first 200 primes
  (completeness by filtering `range 1224` with an
  own trial-division test, soundness and
  completeness proved; `Nat.nth Nat.Prime k`
  identified with the list entry by induction)
  and a 200-entry floor-root certificate table
  `(n, p, a3, a5, a7, a11, a13, a17)` in two
  chunks of 100, kernel-checked validity and
  coverage: for each odd prime exponent
  `q ∈ {3,5,7,11,13,17}`,
  `a_q ^ q < n * p + 1 < (a_q + 1) ^ q`, and
  larger `q` are excluded since
  `2 ^ 19 > 200 * 1223 + 1 ≥ n * p + 1`;
* a between-consecutive-powers criterion;
* necessary conditions on any equality
  `x ^ q = n * nthPrime + 1` with `q` an odd
  prime: `2 ≤ x` and `2 ^ q ≤ n * nthPrime + 1`.

`n > 200` outside the criterion and the full H2
are untouched. Explicitly non-progress.
Standard definitions only (`Nat.Prime`,
`Nat.nth`). Trial-division / nth-prime machinery
adapted from my own earlier entries.
No `sorry`/`native_decide` (words in comment only).
-/

namespace A232891

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    smallPrimes.all fun d => !(n % d == 0) || d == n

theorem smallPrimes_prime : ∀ d ∈ smallPrimes, d.Prime := by
  decide

theorem smallPrimes_complete :
    ∀ q ∈ List.range 38, q.Prime → q ∈ smallPrimes := by
  decide

theorem isPrimeB_iff {n : ℕ} (hn : n ≤ 1223) :
    isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨hn2, hall⟩ := h
    by_contra hnp
    set q := n.minFac with hqdef
    have hqprime : q.Prime := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ n := Nat.minFac_dvd n
    have hqlt : q < n :=
      (Nat.not_prime_iff_minFac_lt hn2).1 hnp
    have hqle : q ≤ 37 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨m, hm⟩ := hqdvd
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h2 | h2
        · interval_cases m
          · simp at hm; omega
          · simp at hm; omega
        · exact h2
      have hmlt : m < q := by
        by_contra hge
        push Not at hge
        have hbig : 1369 < n := by
          calc 1369 = 37 * 37 := by norm_num
            _ < q * q := by nlinarith [hgt]
            _ ≤ q * m := Nat.mul_le_mul_left q hge
            _ = n := hm.symm
        omega
      obtain ⟨r, hrprime, hrdvd⟩ :=
        Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hrle : r ≤ m := Nat.le_of_dvd (by omega) hrdvd
      have hqr : q ≤ r :=
        Nat.minFac_le_of_dvd hrprime.two_le
          (hrdvd.trans ⟨q, by rw [hm]; ring⟩)
      omega
    have hqmem : q ∈ smallPrimes :=
      smallPrimes_complete q
        (List.mem_range.2 (by omega)) hqprime
    have hallq := hall q hqmem
    simp only [Bool.or_eq_true, beq_iff_eq] at hallq
    rcases hallq with hmod | heq
    · have h0 : n % q = 0 := Nat.mod_eq_zero_of_dvd hqdvd
      simp [h0] at hmod
    · omega
  · intro hp
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hmod : n % d = 0
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdprime : d.Prime := smallPrimes_prime d hd
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · have hd2 := hdprime.two_le; omega
      · simp [hself]
    · simp [hmod]

def primeList : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223]

theorem primeList_length : primeList.length = 200 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem primeList_filter :
    (List.range 1224).filter isPrimeB = primeList := by
  decide +kernel

theorem mem_primeList_of_prime {x : ℕ} (hx : x.Prime)
    (hxle : x ≤ 1223) : x ∈ primeList := by
  rw [← primeList_filter]
  simp only [List.mem_filter, List.mem_range]
  exact ⟨by omega, (isPrimeB_iff hxle).2 hx⟩

theorem prime_of_mem_primeList {x : ℕ} (hx : x ∈ primeList) :
    x.Prime ∧ x ≤ 1223 := by
  have hxf : x ∈ (List.range 1224).filter isPrimeB := by
    rw [primeList_filter]; exact hx
  simp only [List.mem_filter, List.mem_range] at hxf
  exact ⟨(isPrimeB_iff (by omega)).1 hxf.2, by omega⟩

def adjB (B : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t =>
      (decide (a < b) && decide (b - a ≤ B)) && adjB B (b :: t)

theorem primeList_adj : adjB 100 primeList = true := by
  decide +kernel

theorem adjB_get {B : ℕ} {l : List ℕ} (h : adjB B l = true)
    (k : ℕ) (hk : k + 1 < l.length) :
    l[k]'(by omega) < l[k + 1]'hk ∧
      l[k + 1]'hk - l[k]'(by omega) ≤ B := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases t with
    | nil => simp at hk
    | cons b t =>
      simp only [adjB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hgap⟩, hrest⟩ := h
      cases k with
      | zero => exact ⟨hab, hgap⟩
      | succ k =>
        have hk' : k + 1 < (b :: t).length := by
          simp only [List.length_cons] at hk ⊢; omega
        have hrec := ih hrest k hk'
        simpa using hrec

theorem adjB_get_lt_aux {B : ℕ} {l : List ℕ} (h : adjB B l = true) :
    ∀ d i (hi : i + d + 1 < l.length),
      l[i]'(by omega) < l[i + d + 1]'hi := by
  intro d
  induction d with
  | zero =>
    intro i hi
    exact (adjB_get h i (by simpa using hi)).1
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := (adjB_get h (i + d + 1) (by omega)).1
    exact lt_trans h1 h2

theorem adjB_get_lt {B : ℕ} {l : List ℕ} (h : adjB B l = true)
    {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l[i]'(by omega) < l[j]'hj := by
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  subst hd
  exact adjB_get_lt_aux h d i hj

theorem nth_prime_eq_get (k : ℕ) (hk : k < 200) :
    Nat.nth Nat.Prime k = primeList[k]'(by
      rw [primeList_length]; exact hk) := by
  induction k with
  | zero =>
    have hleast := Nat.isLeast_nth_of_infinite
      Nat.infinite_setOfPred_prime 0
    have h0 : primeList[0]'(by
        rw [primeList_length]; norm_num) = 2 := by
      decide +kernel
    apply le_antisymm
    · apply hleast.2
      refine ⟨?_, fun k hk => by omega⟩
      rw [h0]; norm_num
    · have hprime : (Nat.nth Nat.Prime 0).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
      rw [h0]
      exact hprime.two_le
  | succ k ih =>
    have hk' : k < 200 := by omega
    have ih' := ih hk'
    have hleast := Nat.isLeast_nth_of_infinite
      Nat.infinite_setOfPred_prime (k + 1)
    apply le_antisymm
    · apply hleast.2
      constructor
      · have hmem : primeList[k + 1]'(by
            rw [primeList_length]; exact hk) ∈ primeList :=
          List.getElem_mem _
        exact (prime_of_mem_primeList hmem).1
      · intro i hi
        have hmono : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime k :=
          Nat.nth_le_nth' (by omega) (fun hf =>
            absurd hf Nat.infinite_setOfPred_prime)
        rw [ih'] at hmono
        have hlt := (adjB_get primeList_adj k (by
          rw [primeList_length]; exact hk)).1
        exact lt_of_le_of_lt hmono hlt
    · by_contra hlt
      push Not at hlt
      have hprime : (Nat.nth Nat.Prime (k + 1)).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
      have hgt : primeList[k]'(by rw [primeList_length]; exact hk') <
          Nat.nth Nat.Prime (k + 1) := by
        have hgt' := hleast.1.2 k (by omega)
        rwa [ih'] at hgt'
      have hle_last : Nat.nth Nat.Prime (k + 1) ≤ 1223 := by
        have hmem : primeList[k + 1]'(by
            rw [primeList_length]; exact hk) ∈ primeList :=
          List.getElem_mem _
        have hle := (prime_of_mem_primeList hmem).2
        omega
      have hmem := mem_primeList_of_prime hprime hle_last
      obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.1 hmem
      rw [primeList_length] at hm
      have hkm : k < m := by
        by_contra hge
        push Not at hge
        rcases Nat.lt_or_eq_of_le hge with hlt' | heq
        · have hlt'' := adjB_get_lt primeList_adj hlt'
            (by rw [primeList_length]; exact hk')
          omega
        · subst heq; omega
      have hmk : m < k + 1 := by
        by_contra hge
        push Not at hge
        rcases Nat.lt_or_eq_of_le hge with hlt' | heq
        · have hlt'' := adjB_get_lt primeList_adj hlt'
            (by rw [primeList_length]; exact hm)
          omega
        · subst heq; omega
      omega

abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def rootOk (V q a : ℕ) : Bool :=
  decide (a ^ q < V ∧ V < (a + 1) ^ q)

def entryOk (e : Entry) : Bool :=
  decide (1 ≤ e.1 ∧ e.1 ≤ 200 ∧ e.2.1 ≤ 1223 ∧
    (primeList[e.1 - 1]? = some e.2.1)) &&
  rootOk (e.1 * e.2.1 + 1) 3 e.2.2.1 &&
  rootOk (e.1 * e.2.1 + 1) 5 e.2.2.2.1 &&
  rootOk (e.1 * e.2.1 + 1) 7 e.2.2.2.2.1 &&
  rootOk (e.1 * e.2.1 + 1) 11 e.2.2.2.2.2.1 &&
  rootOk (e.1 * e.2.1 + 1) 13 e.2.2.2.2.2.2.1 &&
  rootOk (e.1 * e.2.1 + 1) 17 e.2.2.2.2.2.2.2

theorem ne_of_rootOk {V q a x : ℕ}
    (h : a ^ q < V ∧ V < (a + 1) ^ q) : V ≠ x ^ q := by
  intro heq
  by_cases hxa : x ≤ a
  · have hle : x ^ q ≤ a ^ q := Nat.pow_le_pow_left hxa q
    omega
  · have hle : (a + 1) ^ q ≤ x ^ q :=
      Nat.pow_le_pow_left (by omega) q
    omega

theorem odd_prime_le_seventeen {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq17 : q ≤ 17) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  interval_cases q <;> norm_num at hq <;> tauto

theorem conclusion_of_entryOk {e : Entry}
    (h : entryOk e = true) (x q : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    e.1 * Nat.nth Nat.Prime (e.1 - 1) + 1 ≠ x ^ q := by
  rw [entryOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hdec, r3⟩, r5⟩, r7⟩, r11⟩, r13⟩, r17⟩ := h
  obtain ⟨hn1, hn200, hp1223, hget⟩ := of_decide_eq_true hdec
  rw [rootOk] at r3 r5 r7 r11 r13 r17
  replace r3 := of_decide_eq_true r3
  replace r5 := of_decide_eq_true r5
  replace r7 := of_decide_eq_true r7
  replace r11 := of_decide_eq_true r11
  replace r13 := of_decide_eq_true r13
  replace r17 := of_decide_eq_true r17
  have hnth : Nat.nth Nat.Prime (e.1 - 1) = e.2.1 := by
    rw [nth_prime_eq_get (e.1 - 1) (by omega)]
    have hlt : e.1 - 1 < primeList.length := by
      rw [primeList_length]; omega
    have hget' : primeList[e.1 - 1]'hlt = e.2.1 :=
      Option.some.inj (by rw [← hget, List.getElem?_eq_getElem])
    exact hget'
  rw [hnth]
  have hV : e.1 * e.2.1 + 1 ≤ 244601 := by nlinarith
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hp2 : 2 ≤ e.2.1 :=
    (prime_of_mem_primeList (List.mem_of_getElem? hget)).1.two_le
  by_cases hx : x ≤ 1
  · intro heq
    have hle : x ^ q ≤ 1 ^ q := Nat.pow_le_pow_left hx q
    simp at hle
    nlinarith
  · push Not at hx
    by_cases hq17 : q ≤ 17
    · have hqlist := odd_prime_le_seventeen hq hq2 hq17
      rcases hqlist with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ne_of_rootOk r3
      · exact ne_of_rootOk r5
      · exact ne_of_rootOk r7
      · exact ne_of_rootOk r11
      · exact ne_of_rootOk r13
      · exact ne_of_rootOk r17
    · push Not at hq17
      have hq18 : q ≠ 18 := by
        intro h; subst h; norm_num at hq
      intro heq
      have h1 : 2 ^ 19 ≤ x ^ q := by
        calc 2 ^ 19 ≤ 2 ^ q :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ x ^ q := Nat.pow_le_pow_left hx q
      have h19 : (524288 : ℕ) ≤ x ^ q := h1
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def table1 : List Entry := [(1,2,1,1,1,1,1,1), (2,3,1,1,1,1,1,1), (3,5,2,1,1,1,1,1), (4,7,3,1,1,1,1,1), (5,11,3,2,1,1,1,1), (6,13,4,2,1,1,1,1), (7,17,4,2,1,1,1,1), (8,19,5,2,2,1,1,1), (9,23,5,2,2,1,1,1), (10,29,6,3,2,1,1,1), (11,31,6,3,2,1,1,1), (12,37,7,3,2,1,1,1), (13,41,8,3,2,1,1,1), (14,43,8,3,2,1,1,1), (15,47,8,3,2,1,1,1), (16,53,9,3,2,1,1,1), (17,59,10,3,2,1,1,1), (18,61,10,4,2,1,1,1), (19,67,10,4,2,1,1,1), (20,71,11,4,2,1,1,1), (21,73,11,4,2,1,1,1), (22,79,12,4,2,1,1,1), (23,83,12,4,2,1,1,1), (24,89,12,4,2,2,1,1), (25,97,13,4,3,2,1,1), (26,101,13,4,3,2,1,1), (27,103,14,4,3,2,1,1), (28,107,14,4,3,2,1,1), (29,109,14,5,3,2,1,1), (30,113,15,5,3,2,1,1), (31,127,15,5,3,2,1,1), (32,131,16,5,3,2,1,1), (33,137,16,5,3,2,1,1), (34,139,16,5,3,2,1,1), (35,149,17,5,3,2,1,1), (36,151,17,5,3,2,1,1), (37,157,17,5,3,2,1,1), (38,163,18,5,3,2,1,1), (39,167,18,5,3,2,1,1), (40,173,19,5,3,2,1,1), (41,179,19,5,3,2,1,1), (42,181,19,5,3,2,1,1), (43,191,20,6,3,2,2,1), (44,193,20,6,3,2,2,1), (45,197,20,6,3,2,2,1), (46,199,20,6,3,2,2,1), (47,211,21,6,3,2,2,1), (48,223,22,6,3,2,2,1), (49,227,22,6,3,2,2,1), (50,229,22,6,3,2,2,1), (51,233,22,6,3,2,2,1), (52,239,23,6,3,2,2,1), (53,241,23,6,3,2,2,1), (54,251,23,6,3,2,2,1), (55,257,24,6,3,2,2,1), (56,263,24,6,3,2,2,1), (57,269,24,6,3,2,2,1), (58,271,25,6,3,2,2,1), (59,277,25,6,3,2,2,1), (60,281,25,7,4,2,2,1), (61,283,25,7,4,2,2,1), (62,293,26,7,4,2,2,1), (63,307,26,7,4,2,2,1), (64,311,27,7,4,2,2,1), (65,313,27,7,4,2,2,1), (66,317,27,7,4,2,2,1), (67,331,28,7,4,2,2,1), (68,337,28,7,4,2,2,1), (69,347,28,7,4,2,2,1), (70,349,29,7,4,2,2,1), (71,353,29,7,4,2,2,1), (72,359,29,7,4,2,2,1), (73,367,29,7,4,2,2,1), (74,373,30,7,4,2,2,1), (75,379,30,7,4,2,2,1), (76,383,30,7,4,2,2,1), (77,389,31,7,4,2,2,1), (78,397,31,7,4,2,2,1), (79,401,31,7,4,2,2,1), (80,409,31,7,4,2,2,1), (81,419,32,8,4,2,2,1), (82,421,32,8,4,2,2,1), (83,431,32,8,4,2,2,1), (84,433,33,8,4,2,2,1), (85,439,33,8,4,2,2,1), (86,443,33,8,4,2,2,1), (87,449,33,8,4,2,2,1), (88,457,34,8,4,2,2,1), (89,461,34,8,4,2,2,1), (90,463,34,8,4,2,2,1), (91,467,34,8,4,2,2,1), (92,479,35,8,4,2,2,1), (93,487,35,8,4,2,2,1), (94,491,35,8,4,2,2,1), (95,499,36,8,4,2,2,1), (96,503,36,8,4,2,2,1), (97,509,36,8,4,2,2,1), (98,521,37,8,4,2,2,1), (99,523,37,8,4,2,2,1), (100,541,37,8,4,2,2,1)]

set_option maxRecDepth 1000000 in
theorem table1_check : table1.all entryOk = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov : (List.range' 1 100).all (fun n => table1.any (fun e => e.1 == n)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def table2 : List Entry := [(101,547,38,8,4,2,2,1), (102,557,38,8,4,2,2,1), (103,563,38,8,4,2,2,1), (104,569,38,9,4,2,2,1), (105,571,39,9,4,2,2,1), (106,577,39,9,4,2,2,1), (107,587,39,9,4,2,2,1), (108,593,40,9,4,2,2,1), (109,599,40,9,4,2,2,1), (110,601,40,9,4,2,2,1), (111,607,40,9,4,2,2,1), (112,613,40,9,4,2,2,1), (113,617,41,9,4,2,2,1), (114,619,41,9,4,2,2,1), (115,631,41,9,4,2,2,1), (116,641,42,9,4,2,2,1), (117,643,42,9,4,2,2,1), (118,647,42,9,4,2,2,1), (119,653,42,9,4,2,2,1), (120,659,42,9,5,2,2,1), (121,661,43,9,5,2,2,1), (122,673,43,9,5,2,2,1), (123,677,43,9,5,2,2,1), (124,683,43,9,5,2,2,1), (125,691,44,9,5,2,2,1), (126,701,44,9,5,2,2,1), (127,709,44,9,5,2,2,1), (128,719,45,9,5,2,2,1), (129,727,45,9,5,2,2,1), (130,733,45,9,5,2,2,1), (131,739,45,9,5,2,2,1), (132,743,46,9,5,2,2,1), (133,751,46,9,5,2,2,1), (134,757,46,10,5,2,2,1), (135,761,46,10,5,2,2,1), (136,769,47,10,5,2,2,1), (137,773,47,10,5,2,2,1), (138,787,47,10,5,2,2,1), (139,797,48,10,5,2,2,1), (140,809,48,10,5,2,2,1), (141,811,48,10,5,2,2,1), (142,821,48,10,5,2,2,1), (143,823,49,10,5,2,2,1), (144,827,49,10,5,2,2,1), (145,829,49,10,5,2,2,1), (146,839,49,10,5,2,2,1), (147,853,50,10,5,2,2,1), (148,857,50,10,5,2,2,1), (149,859,50,10,5,2,2,1), (150,863,50,10,5,2,2,1), (151,877,50,10,5,2,2,2), (152,881,51,10,5,2,2,2), (153,883,51,10,5,2,2,2), (154,887,51,10,5,2,2,2), (155,907,51,10,5,2,2,2), (156,911,52,10,5,2,2,2), (157,919,52,10,5,2,2,2), (158,929,52,10,5,2,2,2), (159,937,53,10,5,2,2,2), (160,941,53,10,5,2,2,2), (161,947,53,10,5,2,2,2), (162,953,53,10,5,2,2,2), (163,967,54,10,5,2,2,2), (164,971,54,10,5,2,2,2), (165,977,54,11,5,2,2,2), (166,983,54,11,5,2,2,2), (167,991,54,11,5,2,2,2), (168,997,55,11,5,2,2,2), (169,1009,55,11,5,2,2,2), (170,1013,55,11,5,2,2,2), (171,1019,55,11,5,2,2,2), (172,1021,55,11,5,2,2,2), (173,1031,56,11,5,3,2,2), (174,1033,56,11,5,3,2,2), (175,1039,56,11,5,3,2,2), (176,1049,56,11,5,3,2,2), (177,1051,57,11,5,3,2,2), (178,1061,57,11,5,3,2,2), (179,1063,57,11,5,3,2,2), (180,1069,57,11,5,3,2,2), (181,1087,58,11,5,3,2,2), (182,1091,58,11,5,3,2,2), (183,1093,58,11,5,3,2,2), (184,1097,58,11,5,3,2,2), (185,1103,58,11,5,3,2,2), (186,1109,59,11,5,3,2,2), (187,1117,59,11,5,3,2,2), (188,1123,59,11,5,3,2,2), (189,1129,59,11,5,3,2,2), (190,1151,60,11,5,3,2,2), (191,1153,60,11,5,3,2,2), (192,1163,60,11,5,3,2,2), (193,1171,60,11,5,3,2,2), (194,1181,61,11,5,3,2,2), (195,1187,61,11,5,3,2,2), (196,1193,61,11,5,3,2,2), (197,1201,61,11,5,3,2,2), (198,1213,62,11,5,3,2,2), (199,1217,62,11,5,3,2,2), (200,1223,62,11,5,3,2,2)]

set_option maxRecDepth 1000000 in
theorem table2_check : table2.all entryOk = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_cov : (List.range' 101 100).all (fun n => table2.any (fun e => e.1 == n)) = true := by decide +kernel


theorem finite_range {n x q : ℕ} (hn : 1 ≤ n) (hn200 : n ≤ 200)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q := by
  have hcov : ∀ (l : List Entry) (lo len : ℕ),
      (List.range' lo len).all (fun n => l.any (fun e => e.1 == n)) = true →
      n ∈ List.range' lo len → ∃ e ∈ l, e.1 = n := by
    intro l lo len hall hmem
    rw [List.all_eq_true] at hall
    have := hall n hmem
    rw [List.any_eq_true] at this
    obtain ⟨e, he, hbeq⟩ := this
    exact ⟨e, he, by simpa using hbeq⟩
  have hmem : ∀ lo len : ℕ, lo ≤ n → n < lo + len →
      n ∈ List.range' lo len := by
    intro lo len h1 h2
    exact List.mem_range'.mpr ⟨n - lo, by omega, by omega⟩
  have finish : ∀ l : List Entry, l.all entryOk = true →
      (∃ e ∈ l, e.1 = n) →
      n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q := by
    intro l hall ⟨e, he, heq⟩
    rw [List.all_eq_true] at hall
    have hc := conclusion_of_entryOk (hall e he) x q hq hq2
    rwa [heq] at hc
  by_cases h : n ≤ 100
  · exact finish table1 table1_check
      (hcov table1 1 100 table1_cov (hmem 1 100 hn (by omega)))
  · exact finish table2 table2_check
      (hcov table2 101 100 table2_cov (hmem 101 100 (by omega) (by omega)))

theorem criterion_between {n x q a : ℕ}
    (h1 : a ^ q < n * Nat.nth Nat.Prime (n - 1) + 1)
    (h2 : n * Nat.nth Nat.Prime (n - 1) + 1 < (a + 1) ^ q) :
    n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q := by
  intro heq
  by_cases hxa : x ≤ a
  · have hle : x ^ q ≤ a ^ q := Nat.pow_le_pow_left hxa q
    omega
  · have hle : (a + 1) ^ q ≤ x ^ q :=
      Nat.pow_le_pow_left (by omega) q
    omega

theorem necessary_of_eq {n x q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (heq : n * Nat.nth Nat.Prime (n - 1) + 1 = x ^ q) :
    2 ≤ x ∧ 2 ^ q ≤ n * Nat.nth Nat.Prime (n - 1) + 1 := by
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hV : 3 ≤ n * Nat.nth Nat.Prime (n - 1) + 1 := by
    have h1 : 1 * 2 ≤ n * Nat.nth Nat.Prime (n - 1) :=
      Nat.mul_le_mul hn hp.two_le
    omega
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have hle : x ^ q ≤ 1 ^ q := Nat.pow_le_pow_left (by omega) q
    simp at hle; omega
  exact ⟨hx2, by rw [heq]; exact Nat.pow_le_pow_left hx2 q⟩

theorem H2_subcase {n x q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (h : n ≤ 200 ∨ ∃ a : ℕ,
      a ^ q < n * Nat.nth Nat.Prime (n - 1) + 1 ∧
      n * Nat.nth Nat.Prime (n - 1) + 1 < (a + 1) ^ q) :
    n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q := by
  rcases h with h | ⟨a, h1, h2⟩
  · exact finite_range hn h hq hq2
  · exact criterion_between h1 h2

#print axioms finite_range
#print axioms criterion_between
#print axioms necessary_of_eq
#print axioms H2_subcase
#print axioms table1_check
#print axioms table1_cov
#print axioms nth_prime_eq_get

end A232891
