import Mathlib.Tactic

/-!
# Erdos242.erdos_242.R1.H1 — subcases (explicitly non-progress)

Stated step H1: for prime `p` with `p % 24 = 1`, there exist
`1 ≤ x < y < z` with `(4 / p : ℚ) = 1 / x + 1 / y + 1 / z`
(the Erdős–Straus equation in its hard residue class).

This file proves two honestly non-progress subcases:

1. A structural identity: if some `d ∣ p + 1` has `d % 4 = 3` and
   `1 < d`, then with `a = (p + d) / 4` and `s = (p + 1) / d` the
   triple `x = a`, `y = a * s`, `z = p * a * s` works, since
   `4 * a * s = p * s + d * s = p * s + p + 1`.  In particular this
   covers every such prime with `p % 168 = 97` (taking `d = 7`).
2. The finite range of primes `p ≤ 10000` with `p % 24 = 1`, by a
   143-entry certificate table checked in the kernel, with an own
   trial-division primality test (completeness proved) for coverage.

Primes `p > 10000` for which `(p + 1) / 2` has all prime factors
`≡ 1 [MOD 4]` are not covered; the full H1 is untouched.  This is
explicitly non-progress.
-/

namespace Erdos242Subcase

/-- Structural subcase: a divisor `d` of `p + 1` with `d % 4 = 3`
gives an Erdős–Straus triple for `p`. -/
theorem exists_triple_of_dvd {p d : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    (hdvd : d ∣ p + 1) (hd4 : d % 4 = 3) (_hd1 : 1 < d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨s, hs⟩ := hdvd
  -- `s ≥ 2`: `s = 0` is impossible and `s = 1` would give
  -- `d = p + 1`, contradicting `d % 4 = 3` and `p % 4 = 1`.
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · interval_cases s
      · simp at hs
      · rw [mul_one] at hs
        omega
    · exact h
  set a := (p + d) / 4 with ha
  have h4a : 4 * a = p + d := by omega
  have ha1 : 1 ≤ a := by
    have := hp.two_le
    omega
  have hkey : 4 * a * s = p * s + p + 1 := by
    linear_combination s * h4a - hs
  refine ⟨a, a * s, p * a * s, ha1, ?_, ?_, ?_⟩
  · have h : a * 2 ≤ a * s := Nat.mul_le_mul_left a hs2
    omega
  · have h1 : 1 ≤ a * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : 2 * (a * s) ≤ p * (a * s) := Nat.mul_le_mul_right (a * s) hp.two_le
    have h2 : p * a * s = p * (a * s) := by ring
    omega
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have hkeyQ : (4 : ℚ) * a * s = p * s + p + 1 := by exact_mod_cast hkey
    push_cast
    calc (4 : ℚ) / p = (p * s + p + 1) / (p * a * s) := by
          rw [div_eq_div_iff hp0 (by positivity)]
          linear_combination (p : ℚ) * hkeyQ
      _ = 1 / a + 1 / (a * s) + 1 / (p * a * s) := by
          field_simp

/-- Concrete subfamily: `p % 168 = 97` gives `7 ∣ p + 1`. -/
theorem exists_triple_of_mod168 {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    (hp168 : p % 168 = 97) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z :=
  exists_triple_of_dvd (d := 7) hp hp24 (by omega) (by norm_num) (by norm_num)

/-- Trial division: `trial p d fuel` checks no divisor of `p` in
`[d, √p]`. -/
def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if d * d > p then true else if p % d == 0 then false else trial p (d + 1) fuel

/-- Own primality test by trial division up to `√p`. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial p 2 p

/-- Completeness of the trial-division primality test. -/
theorem trial_true_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → trial p d fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ fuel ih =>
    intro d hd
    simp only [trial]
    by_cases hdd : d * d > p
    · rw [if_pos hdd]
    · rw [if_neg hdd]
      by_cases hmod : p % d = 0
      · exfalso
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases (Nat.dvd_prime hp).mp hdvd with h | h
        · omega
        · rw [h] at hdd
          have hpp : p * p ≤ p := Nat.le_of_not_gt hdd
          nlinarith [hp.two_le]
      · rw [if_neg (by simp [hmod])]
        exact ih (d + 1) (by omega)

theorem isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, trial_true_of_prime hp p 2 le_rfl⟩

/-- Certificate table: `(p, x, y, z)` for every prime `p ≤ 10000`
with `p % 24 = 1`. -/
def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(73, 20, 292, 730),
    (97, 28, 194, 2716),
    (193, 50, 1930, 4825),
    (241, 66, 723, 15906),
    (313, 80, 5008, 12520),
    (337, 90, 1685, 6066),
    (409, 105, 5726, 12270),
    (433, 112, 6062, 6928),
    (457, 120, 3656, 6855),
    (577, 145, 33466, 167330),
    (601, 154, 6611, 92554),
    (673, 170, 22882, 57205),
    (769, 201, 4614, 103046),
    (937, 240, 14992, 28110),
    (1009, 260, 10090, 52468),
    (1033, 264, 22726, 24792),
    (1129, 286, 24838, 161447),
    (1153, 290, 66874, 167185),
    (1201, 312, 9608, 46839),
    (1249, 330, 6245, 82434),
    (1297, 328, 31128, 319062),
    (1321, 342, 11889, 50198),
    (1489, 378, 40203, 62538),
    (1609, 408, 38616, 109412),
    (1657, 418, 72908, 125932),
    (1753, 448, 24542, 112192),
    (1777, 448, 99512, 113728),
    (1801, 462, 25214, 59433),
    (1873, 480, 28095, 59936),
    (1993, 510, 33881, 59790),
    (2017, 510, 60510, 171445),
    (2089, 528, 91916, 100272),
    (2113, 540, 42260, 57051),
    (2137, 546, 44877, 55562),
    (2161, 552, 49703, 51864),
    (2281, 580, 45620, 132298),
    (2377, 600, 95080, 178275),
    (2473, 630, 37095, 311598),
    (2521, 638, 55462, 804199),
    (2593, 678, 15558, 293009),
    (2617, 660, 143935, 157020),
    (2689, 684, 48402, 204364),
    (2713, 684, 97668, 463923),
    (2833, 714, 118986, 337127),
    (2857, 720, 137136, 257130),
    (2953, 748, 100402, 129932),
    (3001, 760, 114038, 120040),
    (3049, 780, 36588, 396370),
    (3121, 798, 43694, 177897),
    (3169, 798, 120422, 1264431),
    (3217, 810, 144765, 521154),
    (3313, 840, 79512, 231910),
    (3361, 850, 84025, 571370),
    (3433, 888, 27464, 381063),
    (3457, 880, 55312, 380270),
    (3529, 930, 17645, 656394),
    (3673, 924, 282821, 308532),
    (3697, 936, 88728, 432549),
    (3769, 945, 474894, 1017630),
    (3793, 960, 113790, 242752),
    (3889, 996, 46668, 322787),
    (4057, 1026, 109539, 462498),
    (4129, 1050, 86709, 206450),
    (4153, 1050, 103825, 872130),
    (4177, 1050, 350868, 417700),
    (4201, 1056, 369688, 403296),
    (4273, 1080, 170920, 230742),
    (4297, 1080, 309384, 580095),
    (4441, 1128, 106584, 208727),
    (4513, 1144, 99286, 469352),
    (4561, 1144, 474344, 1304446),
    (4657, 1170, 419130, 544869),
    (4729, 1190, 331030, 401965),
    (4801, 1218, 139229, 201642),
    (4969, 1260, 173915, 178884),
    (4993, 1260, 179748, 524265),
    (5113, 1292, 173842, 388588),
    (5209, 1326, 88553, 406302),
    (5233, 1320, 156990, 2302520),
    (5281, 1326, 411918, 1167101),
    (5449, 1386, 98082, 419573),
    (5521, 1386, 546579, 850234),
    (5569, 1413, 100242, 1748666),
    (5641, 1428, 118461, 2685116),
    (5689, 1428, 477876, 1353982),
    (5737, 1440, 550752, 1032660),
    (5857, 1472, 374848, 1077688),
    (5881, 1480, 235240, 4351940),
    (5953, 1504, 190496, 559582),
    (6073, 1530, 309723, 546570),
    (6121, 1554, 128541, 452954),
    (6217, 1566, 335718, 540879),
    (6337, 1596, 361209, 532308),
    (6361, 1638, 57249, 1157702),
    (6481, 1648, 103696, 1335086),
    (6529, 1656, 150167, 470088),
    (6553, 1650, 432498, 491475),
    (6577, 1656, 453813, 473544),
    (6673, 1680, 320304, 934220),
    (6793, 1710, 305685, 1290670),
    (6841, 1716, 978263, 1067196),
    (6961, 1750, 487270, 870125),
    (7057, 1768, 1467856, 1919504),
    (7129, 1792, 399224, 1825024),
    (7177, 1800, 861240, 1614825),
    (7297, 1840, 335662, 583760),
    (7321, 1840, 585680, 841915),
    (7369, 1850, 736900, 1090612),
    (7393, 1856, 643191, 1419456),
    (7417, 1860, 890040, 1839416),
    (7489, 1904, 119824, 1782382),
    (7537, 1900, 376850, 572812),
    (7561, 1914, 219269, 499026),
    (7681, 1924, 1136788, 7389122),
    (7753, 1947, 511698, 2744562),
    (7873, 1984, 488126, 503872),
    (7993, 2006, 815286, 1414761),
    (8017, 2034, 144306, 2717763),
    (8089, 2046, 266937, 501518),
    (8161, 2052, 440694, 1860708),
    (8209, 2064, 394032, 4235844),
    (8233, 2088, 148194, 5730168),
    (8329, 2100, 349818, 832900),
    (8353, 2108, 284002, 1035772),
    (8377, 2100, 1407336, 1675400),
    (8521, 2140, 511260, 5470482),
    (8641, 2184, 336999, 483896),
    (8689, 2184, 729876, 903656),
    (8713, 2208, 200399, 836448),
    (8737, 2200, 349480, 2402675),
    (8761, 2214, 359201, 473094),
    (8929, 2256, 419663, 428592),
    (9001, 2280, 216024, 855095),
    (9049, 2268, 1465938, 2280348),
    (9241, 2325, 462050, 1718826),
    (9337, 2340, 1680660, 2184858),
    (9433, 2376, 509382, 830104),
    (9601, 2408, 806484, 9908232),
    (9649, 2420, 1167529, 2122780),
    (9697, 2460, 193940, 1192731),
    (9721, 2478, 136094, 1720617),
    (9769, 2460, 586140, 801058),
    (9817, 2484, 265059, 903164)]

/-- Boolean check of one table entry: `1 ≤ x < y < z` and the
cross-multiplied Erdős–Straus equation `4xyz = p(xy + yz + zx)`. -/
def entryOk (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (1 ≤ e.2.1) && (e.2.1 < e.2.2.1) && (e.2.2.1 < e.2.2.2) &&
    (4 * e.2.1 * e.2.2.1 * e.2.2.2 ==
      e.1 * (e.2.1 * e.2.2.1 + e.2.2.1 * e.2.2.2 + e.2.2.2 * e.2.1))

theorem table_check : table.all entryOk = true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
/-- Coverage: every `p ≤ 10000` passing the primality test with
`p % 24 = 1` occurs in the table. -/
theorem coverage_check :
    (List.range 10001).all (fun p =>
      !isPrimeBool p || !(p % 24 == 1) || table.any (fun e => e.1 == p)) = true := by
  decide

/-- Finite-range subcase: primes `p ≤ 10000` with `p % 24 = 1`. -/
theorem exists_triple_of_le {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    (hple : p ≤ 10000) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcov := (List.all_eq_true.mp coverage_check) p
    (List.mem_range.mpr (by omega))
  simp only [isPrimeBool_of_prime hp, hp24, Bool.not_true, beq_self_eq_true,
    Bool.false_or] at hcov
  obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hcov
  have hep : e.1 = p := by simpa using he_eq
  have hok : entryOk e = true := (List.all_eq_true.mp table_check) e he_mem
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨hx1, hxy⟩, hyz⟩, heq⟩ := hok
  refine ⟨e.2.1, e.2.2.1, e.2.2.2, hx1, hxy, hyz, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hx0 : (e.2.1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : e.2.1 ≠ 0)
  have hy0 : (e.2.2.1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : e.2.2.1 ≠ 0)
  have hz0 : (e.2.2.2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : e.2.2.2 ≠ 0)
  have heqQ : (4 : ℚ) * e.2.1 * e.2.2.1 * e.2.2.2 =
      p * (e.2.1 * e.2.2.1 + e.2.2.1 * e.2.2.2 + e.2.2.2 * e.2.1) := by
    rw [← hep]
    exact_mod_cast heq
  calc (4 / p : ℚ) =
        (e.2.1 * e.2.2.1 + e.2.2.1 * e.2.2.2 + e.2.2.2 * e.2.1) /
          (e.2.1 * e.2.2.1 * e.2.2.2) := by
        rw [div_eq_div_iff hp0 (by positivity)]
        linear_combination heqQ
    _ = 1 / e.2.1 + 1 / e.2.2.1 + 1 / e.2.2.2 := by
        field_simp
        ring

/-- Combined subcase statement, in the shape of H1. -/
theorem H1_subcase {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1)
    (h : p ≤ 10000 ∨ ∃ d : ℕ, d ∣ p + 1 ∧ d % 4 = 3 ∧ 1 < d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h with hle | ⟨d, hdvd, hd4, hd1⟩
  · exact exists_triple_of_le hp hp24 hle
  · exact exists_triple_of_dvd hp hp24 hdvd hd4 hd1

#print axioms exists_triple_of_dvd
#print axioms exists_triple_of_mod168
#print axioms table_check
#print axioms coverage_check
#print axioms exists_triple_of_le
#print axioms H1_subcase

end Erdos242Subcase
