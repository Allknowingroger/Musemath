/-
Left to Solve oeis-a235334.R1.H1 — DISPROOF of the stated step,
plus a finite-range corrected check.

Stated H1 (statement lines only, as dealt by the desk):
  ∀ u : ℕ, 1 ≤ u →
    (∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
    (2 * u ^ 2 - 1).Prime

This is false at u = 1: (2-1)*(2+1) = 3, the positive factor pairs
(1,3), (3,1) have sum 4 = 2^2, so the hypothesis holds, but the
conclusion is (1).Prime.  (Presumably u > 1 was intended; the
corrected implication is verified below for 2 ≤ u ≤ 200 by a
certificate table: either 2u^2-1 is prime by own trial division, or
an explicit factor pair of (2u^2-1)(2u^2+1) has non-square sum.)
No sorry / native_decide.  Independent work; handoffs/reviews/
upstream proof bodies not read.  Crowding unverified (desk metadata
carries no open-PR count).
-/
import Mathlib.Tactic

namespace A235334

/-- The stated H1, restated exactly. -/
def H1 : Prop :=
  ∀ u : ℕ, 1 ≤ u →
    (∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
    (2 * u ^ 2 - 1).Prime

/-- The hypothesis holds at u = 1. -/
theorem hyp_one : ∀ a b : ℕ, 0 < a → 0 < b →
    a * b = (2 * 1 ^ 2 - 1) * (2 * 1 ^ 2 + 1) → IsSquare (a + b) := by
  intro a b ha hb hab
  norm_num at hab
  have ha3 : a ≤ 3 := by
    by_contra h
    push Not at h
    have : 3 < a * b := by nlinarith
    omega
  interval_cases a
  · have : b = 3 := by omega
    subst this; exact ⟨2, by norm_num⟩
  · omega
  · have : b = 1 := by omega
    subst this; exact ⟨2, by norm_num⟩

/-- DISPROOF of the stated H1 (counterexample u = 1). -/
theorem not_H1 : ¬ H1 := by
  intro h
  have := h 1 le_rfl hyp_one
  norm_num at this

/-- The two obvious factor pairs always have square sum. -/
theorem pair_mid {u : ℕ} (hu : 1 ≤ u) :
    IsSquare ((2 * u ^ 2 - 1) + (2 * u ^ 2 + 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  exact ⟨2 * (v + 1), by ring_nf; omega⟩

theorem pair_one {u : ℕ} (hu : 1 ≤ u) :
    IsSquare (1 + (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  refine ⟨2 * (v + 1) ^ 2, ?_⟩
  have e1 : 2 * (v + 1) ^ 2 - 1 = 2 * v ^ 2 + 4 * v + 1 := by
    have h2 : 2 * (v + 1) ^ 2 = 2 * v ^ 2 + 4 * v + 2 := by ring
    omega
  rw [e1]; ring

/-- Odd primes up to 283 (283^2 > 2*200^2-1 = 79999). -/
def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

/-- Trial-division primality test, correct for n ≤ 79999. -/
def isPrimeB (n : ℕ) : Bool :=
  n == 2 || (3 ≤ n && n % 2 == 1 &&
    smallPrimes.all (fun p => p * p > n || n % p != 0))

set_option maxRecDepth 10000 in
theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

set_option maxRecDepth 10000 in
theorem mem_smallPrimes_of_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hle : q ≤ 283) : q ∈ smallPrimes := by
  have h : ∀ q ∈ List.range 284, q.Prime → q = 2 ∨ q ∈ smallPrimes := by
    decide
  rcases h q (List.mem_range.mpr (by omega)) hq with rfl | hmem
  · exact absurd rfl h2
  · exact hmem

theorem prime_of_isPrimeB {n : ℕ} (hn : n ≤ 79999)
    (h : isPrimeB n = true) : n.Prime := by
  by_contra hnp
  by_cases h2 : n = 2
  · exact hnp (h2 ▸ Nat.prime_two)
  simp only [isPrimeB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  rcases h with h' | ⟨⟨h3, hodd⟩, hall⟩
  · exact h2 h'
  set q := n.minFac with hqdef
  have hqprime : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ n := Nat.minFac_dvd n
  have hqle : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hq283 : q ≤ 283 := by
    by_contra hc
    push Not at hc
    nlinarith
  by_cases hq2 : q = 2
  · obtain ⟨m, hm⟩ := hqdvd
    rw [hq2] at hm
    omega
  · have hqmem : q ∈ smallPrimes :=
      mem_smallPrimes_of_prime hqprime hq2 hq283
    have hthis := hall q hqmem
    simp only [bne_iff_ne, ne_eq]
      at hthis
    rcases hthis with hgt | hmod
    · nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hqdvd)

/-- Certificate table for 2 ≤ u ≤ 200: (u, a, b, k); a = 0 means
2u^2-1 prime (trial division), else a*b = (2u^2-1)(2u^2+1) and
k^2 < a+b < (k+1)^2. -/
def table : List (ℕ × ℕ × ℕ × ℕ) :=
[   (2,0,0,0), (3,0,0,0), (4,0,0,0), (5,3,833,28),
   (6,0,0,0), (7,0,0,0), (8,0,0,0), (9,7,3749,61),
   (10,0,0,0), (11,0,0,0), (12,7,11849,108), (13,0,0,0),
   (14,3,51221,226), (15,0,0,0), (16,3,87381,295), (17,0,0,0),
   (18,0,0,0), (19,3,173761,416), (20,3,213333,461), (21,0,0,0),
   (22,0,0,0), (23,3,373121,610), (24,0,0,0), (25,0,0,0),
   (26,3,609301,780), (27,31,68573,261), (28,0,0,0), (29,3,943041,971),
   (30,7,462857,680), (31,3,1231361,1109), (32,3,1398101,1182), (33,7,677669,823),
   (34,0,0,0), (35,3,2000833,1414), (36,0,0,0), (37,3,2498881,1580),
   (38,0,0,0), (39,0,0,0), (40,3,3413333,1847), (41,0,0,0),
   (42,0,0,0), (43,0,0,0), (44,3,4997461,2235), (45,0,0,0),
   (46,0,0,0), (47,3,6506241,2550), (48,11,1930333,1389), (49,0,0,0),
   (50,0,0,0), (51,7,3865829,1966), (52,0,0,0), (53,3,10520641,3243),
   (54,7,4858889,2204), (55,3,12200833,3492), (56,0,0,0), (57,67,630209,793),
   (58,3,15088661,3884), (59,0,0,0), (60,19,2728421,1651), (61,3,18461121,4296),
   (62,0,0,0), (63,0,0,0), (64,0,0,0), (65,3,23800833,4878),
   (66,31,2448353,1564), (67,3,26868161,5183), (68,3,28508501,5339), (69,0,0,0),
   (70,3,32013333,5658), (71,3,33882241,5820), (72,7,15356489,3918), (73,0,0,0),
   (74,3,39982101,6323), (75,7,18080357,4252), (76,0,0,0), (77,3,46870721,6846),
   (78,23,6437401,2537), (79,3,51933441,7206), (80,0,0,0), (81,0,0,0),
   (82,3,60282901,7764), (83,3,63277761,7954), (84,11,18104413,4254), (85,0,0,0),
   (86,3,72934421,8540), (87,0,0,0), (88,3,79959381,8942), (89,3,83656321,9146),
   (90,17,15437647,3929), (91,0,0,0), (92,0,0,0), (93,7,42745829,6538),
   (94,3,104099861,10202), (95,0,0,0), (96,7,48534089,6966), (97,3,118039041,10864),
   (98,0,0,0), (99,17,22602259,4754), (100,3,133333333,11547), (101,3,138747201,11779),
   (102,0,0,0), (103,3,150067841,12250), (104,3,155981141,12489), (105,17,28600147,5347),
   (106,3,168330261,12974), (107,3,174772801,13220), (108,0,0,0), (109,0,0,0),
   (110,3,195213333,13971), (111,19,31959377,5653), (112,0,0,0), (113,0,0,0),
   (114,7,96512009,9824), (115,0,0,0), (116,3,241418581,15537), (117,7,107079269,10347),
   (118,0,0,0), (119,3,267378561,16351), (120,31,26756129,5172), (121,3,285811841,16905),
   (122,3,295377941,17186), (123,79,11589197,3404), (124,3,315228501,17754), (125,0,0,0),
   (126,0,0,0), (127,0,0,0), (128,3,357913941,18918), (129,23,48160501,6939),
   (130,3,380813333,19514), (131,3,392666561,19815), (132,0,0,0), (133,3,417200961,20425),
   (134,0,0,0), (135,7,189800357,13776), (136,3,456136021,21357), (137,0,0,0),
   (138,7,207242249,14395), (139,3,497734721,22309), (140,0,0,0), (141,0,0,0),
   (142,3,542115861,23283), (143,0,0,0), (144,67,25670549,5066), (145,3,589400833,24277),
   (146,3,605829141,24613), (147,11,169799593,13030), (148,3,639713621,25292), (149,3,657179201,25635),
   (150,11,184090909,13568), (151,3,693180801,26328), (152,3,711726421,26678), (153,0,0,0),
   (154,0,0,0), (155,0,0,0), (156,7,338423369,18396), (157,0,0,0),
   (158,0,0,0), (159,7,365216549,19110), (160,0,0,0), (161,3,895864321,29930),
   (162,73,37739591,6143), (163,3,941215681,30679), (164,0,0,0), (165,0,0,0),
   (166,3,1012444181,31818), (167,3,1037061761,32203), (168,19,167704037,12950), (169,3,1087640961,32979),
   (170,3,1113613333,33370), (171,0,0,0), (172,0,0,0), (173,3,1194326721,34559),
   (174,19,192976037,13891), (175,3,1250520833,35362), (176,3,1279350101,35768), (177,7,560860709,23682),
   (178,0,0,0), (179,0,0,0), (180,7,599862857,24492), (181,0,0,0),
   (182,3,1462932501,38248), (183,0,0,0), (184,3,1528304981,39093), (185,0,0,0),
   (186,0,0,0), (187,3,1630441281,40378), (188,0,0,0), (189,199,25648037,5064),
   (190,3,1737613333,41684), (191,3,1774484481,42124), (192,0,0,0), (193,3,1849984001,43011),
   (194,3,1888624661,43458), (195,59,98027161,9900), (196,0,0,0), (197,0,0,0),
   (198,7,878259209,29635), (199,0,0,0), (200,0,0,0)]

def entryOk (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (u, a, b, k) := e
  if a == 0 then isPrimeB (2 * u ^ 2 - 1)
  else decide (0 < a ∧ 0 < b ∧
    a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) ∧
    k ^ 2 < a + b ∧ a + b < (k + 1) ^ 2)

set_option maxRecDepth 100000 in
theorem table_ok : table.all entryOk = true := by decide

set_option maxRecDepth 100000 in
theorem table_coverage : table.map Prod.fst = List.range' 2 199 := by
  decide

/-- Corrected implication, finite range 2 ≤ u ≤ 200. -/
theorem corrected_range : ∀ u : ℕ, 2 ≤ u → u ≤ 200 →
    (∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
    (2 * u ^ 2 - 1).Prime := by
  intro u hu2 hu200 hyp
  have hmem : u ∈ table.map Prod.fst := by
    rw [table_coverage]
    exact List.mem_range'.mpr ⟨u - 2, by omega, by omega⟩
  obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
  obtain ⟨u', a, b, k⟩ := e
  simp only at hfst
  subst hfst
  have hok : entryOk (u', a, b, k) = true :=
    List.all_eq_true.mp table_ok _ he
  by_cases ha0 : a = 0
  · subst ha0
    simp only [entryOk, beq_self_eq_true, if_true] at hok
    have hbound : 2 * u' ^ 2 - 1 ≤ 79999 := by
      have hsq : u' ^ 2 ≤ 200 ^ 2 := Nat.pow_le_pow_left hu200 2
      omega
    exact prime_of_isPrimeB hbound hok
  · simp only [entryOk, beq_iff_eq, ha0, if_false, decide_eq_true_eq]
      at hok
    obtain ⟨ha, hb, hab, hk1, hk2⟩ := hok
    obtain ⟨r, hr⟩ := hyp a b ha hb hab
    -- r * r = a + b, strictly between k^2 and (k+1)^2: impossible
    have hle : r ≤ k ∨ k + 1 ≤ r := by omega
    rcases hle with hle | hle
    · have : r * r ≤ k * k := Nat.mul_le_mul hle hle
      nlinarith
    · have : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul hle hle
      nlinarith

#print axioms not_H1
#print axioms corrected_range

end A235334
