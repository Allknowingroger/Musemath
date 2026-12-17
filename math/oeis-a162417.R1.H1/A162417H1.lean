import Mathlib.Tactic

/-!
# A162417 step H1: full proof

H1 asks: for every `n` with `2 ≤ n ≤ 100`, if `p` is the greatest prime
below `n ^ 2` and `q` is the least prime above `p`, then `q - p < 2 * n`.

This file proves H1 in full by an explicit certificate table.  For each
`n = 2, …, 100` the table gives `p` and `q`.  A Boolean checker verifies,
for every entry: `p` and `q` are prime (own trial-division test, proved
sound and complete below); `p < n ^ 2 ≤ q`; `q - p < 2 * n`; and no integer
strictly between `p` and `q` is prime.  A proved soundness lemma then shows
`IsGreatest`/`IsLeast` force the given `p, q` to equal the table values,
hence `q - p < 2 * n`.  The table check and the coverage check (`n` runs
over `2, …, 100`) are kernel `decide`; no `native_decide`.
-/

namespace A162417H1

/-- Trial division: test divisors `d, d+1, …` while `d * d ≤ p`,
with `fuel` bounding the number of steps. -/
def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if d * d > p then true else if p % d == 0 then false else trial p (d + 1) fuel

/-- Own primality test by trial division up to `√p`. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial p 2 p

theorem not_dvd_of_trial {p : ℕ} : ∀ (fuel d m : ℕ), trial p d fuel = true →
    d ≤ m → m * m ≤ p → m < d + fuel → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d m _ _ _ hlt; omega
  | succ fuel ih =>
    intro d m h hdm hmp hlt hdvd
    simp only [trial] at h
    by_cases hdd : d * d > p
    · have hle : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hdd] at h
      by_cases hmod : p % d == 0
      · rw [if_pos hmod] at h; exact Bool.false_ne_true h
      · rw [if_neg hmod] at h
        by_cases hmd : m = d
        · subst hmd
          have h0 : p % m = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
          simp [h0] at hmod
        · exact ih (d + 1) m h (by omega) hmp (by omega) hdvd

/-- Soundness of the trial-division primality test. -/
theorem prime_of_isPrimeBool {p : ℕ} (h : isPrimeBool p = true) : p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm2 hmsqrt => ?_⟩
  have hmp : m * m ≤ p := Nat.le_sqrt.mp hmsqrt
  have hmp2 : m ≤ p := le_trans hmsqrt (Nat.sqrt_le_self p)
  exact not_dvd_of_trial p 2 m h.2 hm2 hmp (by omega)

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
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      have hmod : ¬ (p % d == 0) := by
        simp only [beq_iff_eq]
        exact fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h)
      rw [if_neg hmod]
      exact ih (d + 1) (by omega)

theorem isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, trial_true_of_prime hp p 2 le_rfl⟩

/-- A table entry `(n, p, q)`. -/
abbrev Entry := ℕ × ℕ × ℕ

/-- Boolean certificate check for one entry. -/
def checkEntry (e : Entry) : Bool :=
  isPrimeBool e.2.1 && isPrimeBool e.2.2 &&
  decide (e.2.1 < e.1 ^ 2) && decide (e.1 ^ 2 ≤ e.2.2) &&
  decide (e.2.2 - e.2.1 < 2 * e.1) &&
  (List.range' (e.2.1 + 1) (e.2.2 - e.2.1 - 1)).all (fun x => !isPrimeBool x)

/-- Certificate table for `n = 2, …, 100`: `(n, p, q)` with `p` the
greatest prime below `n ^ 2` and `q` the next prime. -/
def table : List Entry :=
  [(2, 3, 5),
    (3, 7, 11),
    (4, 13, 17),
    (5, 23, 29),
    (6, 31, 37),
    (7, 47, 53),
    (8, 61, 67),
    (9, 79, 83),
    (10, 97, 101),
    (11, 113, 127),
    (12, 139, 149),
    (13, 167, 173),
    (14, 193, 197),
    (15, 223, 227),
    (16, 251, 257),
    (17, 283, 293),
    (18, 317, 331),
    (19, 359, 367),
    (20, 397, 401),
    (21, 439, 443),
    (22, 479, 487),
    (23, 523, 541),
    (24, 571, 577),
    (25, 619, 631),
    (26, 673, 677),
    (27, 727, 733),
    (28, 773, 787),
    (29, 839, 853),
    (30, 887, 907),
    (31, 953, 967),
    (32, 1021, 1031),
    (33, 1087, 1091),
    (34, 1153, 1163),
    (35, 1223, 1229),
    (36, 1291, 1297),
    (37, 1367, 1373),
    (38, 1439, 1447),
    (39, 1511, 1523),
    (40, 1597, 1601),
    (41, 1669, 1693),
    (42, 1759, 1777),
    (43, 1847, 1861),
    (44, 1933, 1949),
    (45, 2017, 2027),
    (46, 2113, 2129),
    (47, 2207, 2213),
    (48, 2297, 2309),
    (49, 2399, 2411),
    (50, 2477, 2503),
    (51, 2593, 2609),
    (52, 2699, 2707),
    (53, 2803, 2819),
    (54, 2909, 2917),
    (55, 3023, 3037),
    (56, 3121, 3137),
    (57, 3229, 3251),
    (58, 3361, 3371),
    (59, 3469, 3491),
    (60, 3593, 3607),
    (61, 3719, 3727),
    (62, 3833, 3847),
    (63, 3967, 3989),
    (64, 4093, 4099),
    (65, 4219, 4229),
    (66, 4349, 4357),
    (67, 4483, 4493),
    (68, 4621, 4637),
    (69, 4759, 4783),
    (70, 4889, 4903),
    (71, 5039, 5051),
    (72, 5179, 5189),
    (73, 5323, 5333),
    (74, 5471, 5477),
    (75, 5623, 5639),
    (76, 5749, 5779),
    (77, 5927, 5939),
    (78, 6079, 6089),
    (79, 6229, 6247),
    (80, 6397, 6421),
    (81, 6553, 6563),
    (82, 6719, 6733),
    (83, 6883, 6899),
    (84, 7043, 7057),
    (85, 7219, 7229),
    (86, 7393, 7411),
    (87, 7561, 7573),
    (88, 7741, 7753),
    (89, 7919, 7927),
    (90, 8093, 8101),
    (91, 8273, 8287),
    (92, 8461, 8467),
    (93, 8647, 8663),
    (94, 8831, 8837),
    (95, 9013, 9029),
    (96, 9209, 9221),
    (97, 9403, 9413),
    (98, 9601, 9613),
    (99, 9791, 9803),
    (100, 9973, 10007)]

set_option maxRecDepth 100000 in
theorem table_check : table.all checkEntry = true := by decide

set_option maxRecDepth 100000 in
theorem coverage : table.map Prod.fst = List.range' 2 99 := by decide

/-- Properties of a passing table entry. -/
theorem entry_props {e : Entry} (he : e ∈ table) :
    e.2.1.Prime ∧ e.2.2.Prime ∧ e.2.1 < e.1 ^ 2 ∧ e.1 ^ 2 ≤ e.2.2 ∧
    e.2.2 - e.2.1 < 2 * e.1 ∧
    ∀ x : ℕ, e.2.1 < x → x < e.2.2 → ¬ x.Prime := by
  have h := List.all_eq_true.mp table_check e he
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hq⟩, hplt⟩, hqge⟩, hgap⟩, hnone⟩ := h
  refine ⟨prime_of_isPrimeBool hp, prime_of_isPrimeBool hq, hplt, hqge, hgap, ?_⟩
  intro x hpx hxq hxprime
  have hpq : e.2.1 < e.2.2 := lt_of_lt_of_le hplt hqge
  have hmem : x ∈ List.range' (e.2.1 + 1) (e.2.2 - e.2.1 - 1) := by
    rw [List.mem_range']
    exact ⟨x - (e.2.1 + 1), by omega, by omega⟩
  have hnot := List.all_eq_true.mp hnone x hmem
  rw [isPrimeBool_of_prime hxprime] at hnot
  exact Bool.false_ne_true hnot

/-- H1 in full: for `2 ≤ n ≤ 100`, the prime gap straddling `n ^ 2`
(from the greatest prime below `n ^ 2` to the next prime) is `< 2 * n`. -/
theorem h1 : ∀ n p q : ℕ, 2 ≤ n → n ≤ 100 →
    IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p →
    IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n := by
  intro n p q hn2 hn100 hp hq
  have hnmem : n ∈ List.range' 2 99 := by
    rw [List.mem_range']
    exact ⟨n - 2, by omega, by omega⟩
  rw [← coverage] at hnmem
  obtain ⟨e, he_mem, he_fst⟩ := List.mem_map.mp hnmem
  obtain ⟨n', p₀, q₀⟩ := e
  change n' = n at he_fst
  subst he_fst
  obtain ⟨hp₀, hq₀, hp₀lt, hq₀ge, hgap, hnone⟩ := entry_props he_mem
  change p₀.Prime at hp₀
  change q₀.Prime at hq₀
  change p₀ < n' ^ 2 at hp₀lt
  change n' ^ 2 ≤ q₀ at hq₀ge
  change q₀ - p₀ < 2 * n' at hgap
  change ∀ x : ℕ, p₀ < x → x < q₀ → ¬ x.Prime at hnone
  obtain ⟨⟨hpprime, hplt⟩, hpmax⟩ := hp
  obtain ⟨⟨hqprime, hpq⟩, hqmin⟩ := hq
  have hp₀lep : p₀ ≤ p := hpmax ⟨hp₀, hp₀lt⟩
  have hplep₀ : p ≤ p₀ := by
    by_contra h
    push Not at h
    exact hnone p h (by omega) hpprime
  have hpp₀ : p = p₀ := le_antisymm hplep₀ hp₀lep
  have hqleq₀ : q ≤ q₀ := hqmin ⟨hq₀, by omega⟩
  have hq₀leq : q₀ ≤ q := by
    by_contra h
    push Not at h
    exact hnone q (by omega) h hqprime
  have hqq₀ : q = q₀ := le_antisymm hqleq₀ hq₀leq
  rw [hpp₀, hqq₀]
  exact hgap

#print axioms h1
#print axioms table_check
#print axioms entry_props

end A162417H1
