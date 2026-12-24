import Mathlib.Tactic

/-!
# oeis-a263977.R1.H2 — subcases (explicitly non-progress)

Stated step H2: for every even `k > 300` there
exists a prime `p` with `k^2 + p^2` prime.
Genuine-solve steer: eight scout batches;
structural candidates (oeis-a398229 polynomial
factorisation, `cont` definition not in the
extracted statement; Erdos242 Egyptian-fraction
residues, no parametric identity found;
Erdos324 quintic variant, no small solutions
and no elementary closure; oeis-a007053
`pi(2^n)` a square, no closure; oeis-a040076
Sierpinski-type witnesses, bounded search
killed incomplete; mo-281938 logarithm
separation, equality case hard) analysed with
no elementary full proof. Honestly
non-progress subcases:

* conclusion for even `302 <= k <= 1300`, by a
  500-entry witness table `(i, p)`,
  `k = 302 + 2*i`, in two chunks of 250,
  kernel-checked validity and coverage;
  primality by own trial-division test
  (divisors `2..1316`, soundness proved),
  max witness
  `p = 101`;
* criterion: `k^2 + 4` prime (take `p = 2`);
* necessary conditions on any witness for
  even `k > 300`: `2 <= p`, `p` odd, and
  `k^2 < k^2 + p^2`.

Even `k > 1300` outside the criterion and the
full H2 are untouched. Explicitly non-progress.
Trial-division machinery adapted from my own
earlier entry oeis-a047949.R1.H2 (entry 330).
No `sorry`/`native_decide` (words in comment only).
-/

namespace A263977H2

def trialAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if n < d * d then true
      else !(n % d == 0) && trialAux n (d + 1) fuel

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialAux p 2 1315

theorem trialAux_spec {n r d fuel : ℕ}
    (h : trialAux n d fuel = true) (h1 : d ≤ r) (h2 : r < d + fuel) :
    n < r * r ∨ ¬ r ∣ n := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    rw [trialAux] at h
    by_cases hlt : n < d * d
    · left; nlinarith
    · rw [if_neg hlt, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le h1 with heq | hlt'
      · right
        subst heq
        have hmod : ¬ (n % d == 0) := by simpa using h.1
        simp only [beq_iff_eq] at hmod
        exact fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 1000000 in
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 1730000)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 1316 := by nlinarith
  rcases trialAux_spec h.2 hrp.two_le (by omega) with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Certificate entry `(i, p)`, `k = 302 + 2*i`. -/
abbrev Entry := ℕ × ℕ

def entryOk (e : Entry) : Bool :=
  decide (e.1 < 500) && decide (e.2 ≤ 200) &&
    isPrimeBool e.2 &&
    isPrimeBool ((302 + 2 * e.1) ^ 2 + e.2 ^ 2)

def allEntries : List Entry → Bool
  | [] => true
  | e :: es => entryOk e && allEntries es

theorem entryOk_of_mem {l : List Entry} {e : Entry}
    (hl : allEntries l = true) (he : e ∈ l) :
    entryOk e = true := by
  induction l with
  | nil => simp at he
  | cons a as ih =>
    simp only [allEntries, Bool.and_eq_true] at hl
    rcases List.mem_cons.mp he with rfl | he'
    · exact hl.1
    · exact ih hl.2 he'

theorem conclusion_of_entryOk {e : Entry} (h : entryOk e = true) :
    ∃ p : ℕ, p.Prime ∧ ((302 + 2 * e.1) ^ 2 + p ^ 2).Prime := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨e.2, prime_of_isPrimeBool (by omega) h.1.2, ?_⟩
  apply prime_of_isPrimeBool _ h.2
  nlinarith [h.1.1.1, h.1.1.2]

def table1 : List Entry := [(0, 5), (1, 29), (2, 19), (3, 3), (4, 7), (5, 5), (6, 5), (7, 5), (8, 5), (9, 3), (10, 43), (11, 11), (12, 11), (13, 5), (14, 7), (15, 3), (16, 5), (17, 5), (18, 5), (19, 13), (20, 5), (21, 5), (22, 19), (23, 23), (24, 3), (25, 7), (26, 61), (27, 5), (28, 3), (29, 13), (30, 13), (31, 19), (32, 5), (33, 3), (34, 7), (35, 7), (36, 5), (37, 11), (38, 13), (39, 3), (40, 3), (41, 5), (42, 5), (43, 17), (44, 17), (45, 5), (46, 101), (47, 5), (48, 5), (49, 3), (50, 13), (51, 11), (52, 79), (53, 47), (54, 3), (55, 3), (56, 11), (57, 5), (58, 5), (59, 11), (60, 3), (61, 5), (62, 5), (63, 17), (64, 7), (65, 5), (66, 59), (67, 5), (68, 13), (69, 7), (70, 5), (71, 5), (72, 5), (73, 3), (74, 7), (75, 5), (76, 11), (77, 11), (78, 5), (79, 17), (80, 13), (81, 11), (82, 19), (83, 17), (84, 11), (85, 3), (86, 11), (87, 5), (88, 5), (89, 7), (90, 3), (91, 5), (92, 31), (93, 13), (94, 3), (95, 37), (96, 11), (97, 41), (98, 17), (99, 7), (100, 3), (101, 5), (102, 29), (103, 7), (104, 13), (105, 3), (106, 5), (107, 5), (108, 13), (109, 17), (110, 7), (111, 11), (112, 31), (113, 5), (114, 3), (115, 13), (116, 19), (117, 5), (118, 3), (119, 7), (120, 3), (121, 5), (122, 11), (123, 17), (124, 23), (125, 5), (126, 5), (127, 29), (128, 13), (129, 11), (130, 7), (131, 19), (132, 11), (133, 3), (134, 7), (135, 3), (136, 11), (137, 5), (138, 3), (139, 11), (140, 7), (141, 71), (142, 11), (143, 5), (144, 7), (145, 67), (146, 29), (147, 59), (148, 3), (149, 7), (150, 5), (151, 11), (152, 5), (153, 3), (154, 7), (155, 13), (156, 5), (157, 19), (158, 5), (159, 43), (160, 17), (161, 5), (162, 31), (163, 3), (164, 23), (165, 3), (166, 5), (167, 41), (168, 23), (169, 3), (170, 5), (171, 11), (172, 11), (173, 5), (174, 7), (175, 13), (176, 29), (177, 19), (178, 5), (179, 7), (180, 3), (181, 19), (182, 19), (183, 7), (184, 19), (185, 5), (186, 19), (187, 5), (188, 37), (189, 3), (190, 3), (191, 5), (192, 5), (193, 3), (194, 37), (195, 7), (196, 19), (197, 19), (198, 3), (199, 11), (200, 7), (201, 41), (202, 5), (203, 37), (204, 7), (205, 7), (206, 19), (207, 19), (208, 13), (209, 11), (210, 5), (211, 5), (212, 61), (213, 23), (214, 7), (215, 5), (216, 11), (217, 5), (218, 13), (219, 3), (220, 13), (221, 5), (222, 41), (223, 3), (224, 11), (225, 7), (226, 5), (227, 11), (228, 13), (229, 11), (230, 7), (231, 19), (232, 19), (233, 7), (234, 19), (235, 5), (236, 89), (237, 5), (238, 5), (239, 11), (240, 5), (241, 29), (242, 11), (243, 13), (244, 7), (245, 13), (246, 19), (247, 31), (248, 5), (249, 3)]

set_option maxRecDepth 1000000 in
theorem table1_check : allEntries table1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov : table1.map Prod.fst = List.range' 0 250 := by decide +kernel

def table2 : List Entry := [(250, 3), (251, 11), (252, 5), (253, 7), (254, 11), (255, 3), (256, 19), (257, 29), (258, 3), (259, 11), (260, 17), (261, 41), (262, 19), (263, 5), (264, 11), (265, 5), (266, 5), (267, 41), (268, 5), (269, 13), (270, 5), (271, 19), (272, 41), (273, 7), (274, 3), (275, 5), (276, 29), (277, 5), (278, 37), (279, 7), (280, 5), (281, 31), (282, 11), (283, 43), (284, 23), (285, 7), (286, 5), (287, 41), (288, 5), (289, 23), (290, 17), (291, 5), (292, 19), (293, 5), (294, 3), (295, 7), (296, 29), (297, 41), (298, 7), (299, 7), (300, 3), (301, 11), (302, 11), (303, 5), (304, 3), (305, 5), (306, 5), (307, 29), (308, 23), (309, 17), (310, 3), (311, 29), (312, 29), (313, 13), (314, 13), (315, 13), (316, 5), (317, 5), (318, 17), (319, 11), (320, 13), (321, 5), (322, 19), (323, 7), (324, 13), (325, 3), (326, 5), (327, 29), (328, 3), (329, 17), (330, 5), (331, 11), (332, 31), (333, 3), (334, 7), (335, 7), (336, 11), (337, 19), (338, 43), (339, 11), (340, 3), (341, 11), (342, 5), (343, 7), (344, 7), (345, 17), (346, 5), (347, 29), (348, 13), (349, 11), (350, 7), (351, 5), (352, 19), (353, 5), (354, 3), (355, 13), (356, 5), (357, 11), (358, 5), (359, 7), (360, 5), (361, 5), (362, 11), (363, 3), (364, 7), (365, 7), (366, 19), (367, 5), (368, 5), (369, 11), (370, 7), (371, 5), (372, 11), (373, 3), (374, 13), (375, 17), (376, 29), (377, 19), (378, 5), (379, 19), (380, 23), (381, 41), (382, 11), (383, 17), (384, 11), (385, 3), (386, 11), (387, 29), (388, 3), (389, 13), (390, 23), (391, 19), (392, 5), (393, 3), (394, 7), (395, 17), (396, 5), (397, 5), (398, 5), (399, 7), (400, 3), (401, 19), (402, 11), (403, 7), (404, 11), (405, 3), (406, 31), (407, 19), (408, 23), (409, 17), (410, 13), (411, 31), (412, 61), (413, 5), (414, 7), (415, 3), (416, 5), (417, 19), (418, 5), (419, 11), (420, 37), (421, 41), (422, 19), (423, 5), (424, 11), (425, 37), (426, 19), (427, 11), (428, 23), (429, 7), (430, 17), (431, 31), (432, 5), (433, 47), (434, 11), (435, 17), (436, 5), (437, 31), (438, 7), (439, 7), (440, 37), (441, 11), (442, 31), (443, 5), (444, 3), (445, 17), (446, 5), (447, 5), (448, 5), (449, 31), (450, 13), (451, 19), (452, 5), (453, 23), (454, 7), (455, 5), (456, 29), (457, 11), (458, 5), (459, 19), (460, 3), (461, 41), (462, 31), (463, 3), (464, 11), (465, 5), (466, 19), (467, 29), (468, 7), (469, 11), (470, 5), (471, 11), (472, 5), (473, 37), (474, 31), (475, 3), (476, 29), (477, 5), (478, 3), (479, 19), (480, 3), (481, 5), (482, 29), (483, 3), (484, 13), (485, 7), (486, 11), (487, 31), (488, 17), (489, 13), (490, 13), (491, 59), (492, 11), (493, 17), (494, 19), (495, 5), (496, 5), (497, 5), (498, 5), (499, 3)]

set_option maxRecDepth 1000000 in
theorem table2_check : allEntries table2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_cov : table2.map Prod.fst = List.range' 250 250 := by decide +kernel

theorem finite_range {k : ℕ} (hk : 300 < k) (hle : k ≤ 1300)
    (heven : Even k) :
    ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime := by
  obtain ⟨j, rfl⟩ := heven
  have hj : 151 ≤ j ∧ j ≤ 650 := by omega
  have hkeq : j + j = 302 + 2 * (j - 151) := by omega
  rw [hkeq]
  by_cases h1 : j - 151 < 250
  · have hmem : j - 151 ∈ table1.map Prod.fst := by
      rw [table1_cov]; simp only [List.mem_range']
      exact ⟨j - 151, by omega, by omega⟩
    obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
    rw [← hfst]
    exact conclusion_of_entryOk (entryOk_of_mem table1_check he)
  · have hmem : j - 151 ∈ table2.map Prod.fst := by
      rw [table2_cov]; simp only [List.mem_range']
      exact ⟨j - 151 - 250, by omega, by omega⟩
    obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
    rw [← hfst]
    exact conclusion_of_entryOk (entryOk_of_mem table2_check he)

theorem criterion {k : ℕ} (h : (k ^ 2 + 4).Prime) :
    ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime :=
  ⟨2, Nat.prime_two, by simpa using h⟩

theorem necessary_of_witness {k p : ℕ} (hk : 300 < k)
    (heven : Even k) (hp : p.Prime)
    (hsum : (k ^ 2 + p ^ 2).Prime) :
    2 ≤ p ∧ Odd p ∧ k ^ 2 < k ^ 2 + p ^ 2 := by
  refine ⟨hp.two_le, ?_, by have hpos : 0 < p ^ 2 := pow_pos hp.pos 2; omega⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · exfalso
    obtain ⟨j, rfl⟩ := heven
    have hdvd : 2 ∣ (j + j) ^ 2 + 2 ^ 2 := by
      use 2 * j ^ 2 + 2; ring
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hsum).mp hdvd
    nlinarith
  · exact Nat.odd_iff.mpr hodd

/-- H2 subcase: even `302 ≤ k ≤ 1300`. -/
theorem h2_subcase : ∀ k : ℕ, 300 < k → k ≤ 1300 → 0 < k →
    Even k → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime :=
  fun k hk hle _ heven => finite_range hk hle heven

end A263977H2

#print axioms A263977H2.finite_range
#print axioms A263977H2.criterion
#print axioms A263977H2.necessary_of_witness
#print axioms A263977H2.h2_subcase
#print axioms A263977H2.table1_check
#print axioms A263977H2.table1_cov
