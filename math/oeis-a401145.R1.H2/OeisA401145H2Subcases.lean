import Mathlib.Tactic

/-!
# oeis-a401145.R1.H2 — subcases (explicitly non-progress)

Stated step H2: for every even `n ≥ 4` there is a
finset `s` of positive naturals with sum `n` and
`n + ∏ x ∈ s, x` prime.
Genuine-solve steer: eight scout batches;
structural candidates (oeis-a401145 partition
families, oeis-a014573 Euclid subset-product,
oeis-a338790 sigma = rad^2 classification,
oeis-a236966 Sophie Germain nonsquare,
mo-80690 Egyptian fractions) analysed/searched
with no elementary full proof. In particular the
two-element odd partitions `{a, n-a}` give values
`n + a * (n - a)`; ten simple partition families
left 956 even `n < 5000` uncovered, and no
parametric family was found.
Honestly non-progress subcases:

* conclusion for even `4 ≤ n ≤ 2002`, by a
  1000-entry witness table `(i, a)`, `n = 4 + 2i`,
  `s = {a, n - a}` with `a` odd, in four chunks
  of 250, kernel-checked validity and coverage;
  primality by own trial-division test (divisors
  `2..283`, soundness proved);
* criterion: if `2 * n - 1` is prime then
  `s = {1, n - 1}` gives the conclusion;
* necessary conditions: any witness `s` for even
  `n ≥ 4` consists entirely of odd elements, is
  nonempty, and has at least two elements.

Even `n > 2002` outside the criterion and the
full H2 are untouched. Explicitly non-progress.
Trial-division machinery adapted from my own
earlier entry oeis-a047949.R1.H2 (entry 330).
No `sorry`/`native_decide` (words in comment only).
-/

namespace OeisA401145H2

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 282)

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
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 79903)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 283 := by
    by_contra hc
    push_neg at hc
    have hsq : 284 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  have hmem : n.minFac ∈ List.range' 2 282 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 282).Pairwise (· ≤ ·) := by decide
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Certificate entry `(i, a)` with `n = 4 + 2i`. -/
abbrev Entry := ℕ × ℕ

def entryOk (e : Entry) : Bool :=
  let n := 4 + 2 * e.1
  decide (e.2 % 2 = 1 ∧ e.2 < n ∧ e.2 ≠ n - e.2 ∧
    n + e.2 * (n - e.2) ≤ 79903) &&
    isPrimeBool (n + e.2 * (n - e.2))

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

theorem pair_witness {n a : ℕ} (ha0 : 0 < a) (han : a < n)
    (hne : a ≠ n - a)
    (hp : Nat.Prime (n + a * (n - a))) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧
      ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
  refine ⟨{a, n - a}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · rw [Finset.sum_pair hne]
    omega
  · rw [Finset.prod_pair hne]
    exact hp

theorem conclusion_of_mem {t : List Entry} {lo i : ℕ}
    (hcheck : allEntries t = true)
    (hcov : t.map Prod.fst = List.range' lo 250)
    (hlo : lo ≤ i) (hhi : i < lo + 250) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧
      ∑ x ∈ s, x = 4 + 2 * i ∧
      Nat.Prime (4 + 2 * i + ∏ x ∈ s, x) := by
  have hmem : i ∈ t.map Prod.fst := by
    rw [hcov]
    exact List.mem_range'.mpr ⟨i - lo, by omega, by omega⟩
  rcases List.mem_map.mp hmem with ⟨e, he, hfst⟩
  have h := entryOk_of_mem hcheck he
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : e.1 = i := hfst
  subst h1
  have haodd : e.2 % 2 = 1 := h.1.1
  exact pair_witness (by omega) h.1.2.1 h.1.2.2.1
    (prime_of_isPrimeBool h.1.2.2.2 h.2)

def table1 : List Entry := [(0, 1), (1, 1), (2, 3), (3, 1), (4, 1), (5, 3), (6, 1), (7, 5), (8, 3), (9, 1), (10, 1), (11, 5), (12, 3), (13, 1), (14, 5), (15, 1), (16, 1), (17, 15), (18, 1), (19, 1), (20, 3), (21, 5), (22, 5), (23, 3), (24, 1), (25, 1), (26, 5), (27, 3), (28, 7), (29, 3), (30, 1), (31, 1), (32, 3), (33, 1), (34, 11), (35, 5), (36, 1), (37, 5), (38, 3), (39, 1), (40, 1), (41, 5), (42, 5), (43, 1), (44, 3), (45, 3), (46, 1), (47, 3), (48, 1), (49, 5), (50, 5), (51, 1), (52, 23), (53, 3), (54, 1), (55, 1), (56, 21), (57, 3), (58, 1), (59, 3), (60, 3), (61, 1), (62, 3), (63, 7), (64, 1), (65, 9), (66, 1), (67, 19), (68, 9), (69, 1), (70, 5), (71, 15), (72, 5), (73, 7), (74, 3), (75, 1), (76, 1), (77, 9), (78, 3), (79, 5), (80, 3), (81, 1), (82, 5), (83, 9), (84, 7), (85, 1), (86, 5), (87, 9), (88, 1), (89, 3), (90, 1), (91, 5), (92, 3), (93, 1), (94, 1), (95, 11), (96, 5), (97, 5), (98, 23), (99, 5), (100, 7), (101, 9), (102, 3), (103, 1), (104, 3), (105, 5), (106, 1), (107, 3), (108, 1), (109, 1), (110, 3), (111, 7), (112, 13), (113, 3), (114, 1), (115, 1), (116, 11), (117, 13), (118, 1), (119, 5), (120, 1), (121, 1), (122, 3), (123, 1), (124, 1), (125, 5), (126, 5), (127, 5), (128, 3), (129, 1), (130, 5), (131, 5), (132, 3), (133, 7), (134, 5), (135, 1), (136, 11), (137, 3), (138, 9), (139, 1), (140, 21), (141, 1), (142, 13), (143, 3), (144, 7), (145, 1), (146, 9), (147, 13), (148, 1), (149, 5), (150, 1), (151, 5), (152, 3), (153, 1), (154, 5), (155, 15), (156, 1), (157, 13), (158, 9), (159, 1), (160, 1), (161, 5), (162, 3), (163, 1), (164, 3), (165, 3), (166, 11), (167, 5), (168, 7), (169, 1), (170, 3), (171, 1), (172, 5), (173, 11), (174, 3), (175, 5), (176, 5), (177, 3), (178, 1), (179, 3), (180, 1), (181, 7), (182, 33), (183, 1), (184, 1), (185, 3), (186, 1), (187, 5), (188, 3), (189, 5), (190, 7), (191, 9), (192, 3), (193, 23), (194, 3), (195, 1), (196, 5), (197, 3), (198, 9), (199, 7), (200, 3), (201, 1), (202, 5), (203, 9), (204, 1), (205, 1), (206, 9), (207, 3), (208, 1), (209, 9), (210, 7), (211, 5), (212, 5), (213, 1), (214, 1), (215, 5), (216, 5), (217, 35), (218, 21), (219, 1), (220, 1), (221, 11), (222, 3), (223, 11), (224, 5), (225, 1), (226, 1), (227, 3), (228, 1), (229, 13), (230, 3), (231, 11), (232, 19), (233, 3), (234, 3), (235, 1), (236, 9), (237, 5), (238, 11), (239, 15), (240, 1), (241, 1), (242, 5), (243, 3), (244, 1), (245, 5), (246, 1), (247, 5), (248, 9), (249, 3)]

set_option maxRecDepth 1000000 in
theorem table1_check : allEntries table1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov : table1.map Prod.fst = List.range' 0 250 := by decide +kernel

def table2 : List Entry := [(250, 5), (251, 5), (252, 5), (253, 1), (254, 3), (255, 9), (256, 1), (257, 3), (258, 1), (259, 7), (260, 3), (261, 1), (262, 23), (263, 3), (264, 1), (265, 11), (266, 5), (267, 3), (268, 7), (269, 15), (270, 1), (271, 1), (272, 9), (273, 9), (274, 1), (275, 3), (276, 9), (277, 5), (278, 9), (279, 1), (280, 5), (281, 5), (282, 15), (283, 11), (284, 5), (285, 3), (286, 1), (287, 35), (288, 3), (289, 1), (290, 17), (291, 1), (292, 19), (293, 3), (294, 5), (295, 1), (296, 9), (297, 3), (298, 7), (299, 3), (300, 7), (301, 7), (302, 3), (303, 7), (304, 1), (305, 3), (306, 1), (307, 23), (308, 27), (309, 13), (310, 5), (311, 15), (312, 3), (313, 1), (314, 5), (315, 5), (316, 7), (317, 3), (318, 1), (319, 1), (320, 9), (321, 1), (322, 5), (323, 3), (324, 1), (325, 1), (326, 5), (327, 5), (328, 1), (329, 5), (330, 1), (331, 7), (332, 3), (333, 3), (334, 5), (335, 3), (336, 9), (337, 13), (338, 3), (339, 3), (340, 1), (341, 5), (342, 13), (343, 7), (344, 5), (345, 3), (346, 7), (347, 9), (348, 1), (349, 17), (350, 9), (351, 5), (352, 13), (353, 9), (354, 1), (355, 1), (356, 5), (357, 5), (358, 1), (359, 3), (360, 1), (361, 1), (362, 3), (363, 1), (364, 7), (365, 3), (366, 1), (367, 13), (368, 23), (369, 1), (370, 1), (371, 5), (372, 5), (373, 1), (374, 3), (375, 9), (376, 1), (377, 3), (378, 11), (379, 1), (380, 9), (381, 1), (382, 5), (383, 29), (384, 1), (385, 7), (386, 17), (387, 5), (388, 1), (389, 3), (390, 1), (391, 1), (392, 5), (393, 1), (394, 1), (395, 3), (396, 5), (397, 13), (398, 3), (399, 5), (400, 1), (401, 11), (402, 15), (403, 1), (404, 9), (405, 1), (406, 5), (407, 33), (408, 3), (409, 11), (410, 5), (411, 5), (412, 5), (413, 9), (414, 1), (415, 1), (416, 15), (417, 3), (418, 17), (419, 3), (420, 5), (421, 5), (422, 33), (423, 1), (424, 5), (425, 3), (426, 11), (427, 23), (428, 33), (429, 1), (430, 7), (431, 5), (432, 3), (433, 7), (434, 11), (435, 1), (436, 5), (437, 9), (438, 1), (439, 11), (440, 3), (441, 7), (442, 5), (443, 9), (444, 1), (445, 1), (446, 5), (447, 3), (448, 7), (449, 5), (450, 3), (451, 1), (452, 3), (453, 3), (454, 1), (455, 9), (456, 1), (457, 5), (458, 3), (459, 5), (460, 1), (461, 5), (462, 9), (463, 17), (464, 3), (465, 1), (466, 1), (467, 15), (468, 1), (469, 7), (470, 3), (471, 5), (472, 13), (473, 9), (474, 9), (475, 1), (476, 5), (477, 3), (478, 11), (479, 9), (480, 3), (481, 1), (482, 3), (483, 9), (484, 5), (485, 15), (486, 1), (487, 5), (488, 3), (489, 3), (490, 5), (491, 15), (492, 3), (493, 1), (494, 5), (495, 1), (496, 7), (497, 33), (498, 1), (499, 1)]

set_option maxRecDepth 1000000 in
theorem table2_check : allEntries table2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_cov : table2.map Prod.fst = List.range' 250 250 := by decide +kernel

def table3 : List Entry := [(500, 3), (501, 1), (502, 23), (503, 17), (504, 5), (505, 1), (506, 9), (507, 9), (508, 1), (509, 3), (510, 9), (511, 5), (512, 5), (513, 3), (514, 1), (515, 3), (516, 19), (517, 5), (518, 41), (519, 1), (520, 1), (521, 17), (522, 5), (523, 1), (524, 5), (525, 5), (526, 1), (527, 5), (528, 3), (529, 7), (530, 5), (531, 1), (532, 13), (533, 3), (534, 1), (535, 7), (536, 11), (537, 13), (538, 13), (539, 9), (540, 3), (541, 5), (542, 9), (543, 1), (544, 11), (545, 9), (546, 5), (547, 5), (548, 3), (549, 1), (550, 1), (551, 9), (552, 3), (553, 7), (554, 17), (555, 3), (556, 37), (557, 3), (558, 1), (559, 1), (560, 5), (561, 1), (562, 25), (563, 17), (564, 3), (565, 1), (566, 5), (567, 5), (568, 13), (569, 5), (570, 1), (571, 35), (572, 3), (573, 3), (574, 13), (575, 5), (576, 1), (577, 25), (578, 9), (579, 3), (580, 5), (581, 5), (582, 3), (583, 1), (584, 3), (585, 1), (586, 1), (587, 3), (588, 7), (589, 19), (590, 5), (591, 1), (592, 5), (593, 3), (594, 1), (595, 11), (596, 5), (597, 3), (598, 1), (599, 3), (600, 9), (601, 1), (602, 23), (603, 3), (604, 1), (605, 11), (606, 7), (607, 5), (608, 3), (609, 5), (610, 1), (611, 5), (612, 3), (613, 1), (614, 3), (615, 1), (616, 7), (617, 3), (618, 3), (619, 7), (620, 3), (621, 5), (622, 23), (623, 11), (624, 1), (625, 5), (626, 9), (627, 3), (628, 13), (629, 3), (630, 5), (631, 1), (632, 5), (633, 1), (634, 1), (635, 3), (636, 1), (637, 5), (638, 17), (639, 3), (640, 7), (641, 5), (642, 5), (643, 1), (644, 5), (645, 3), (646, 1), (647, 9), (648, 9), (649, 13), (650, 9), (651, 7), (652, 5), (653, 3), (654, 13), (655, 7), (656, 11), (657, 5), (658, 13), (659, 3), (660, 1), (661, 7), (662, 3), (663, 1), (664, 1), (665, 9), (666, 1), (667, 19), (668, 3), (669, 1), (670, 1), (671, 41), (672, 9), (673, 1), (674, 3), (675, 1), (676, 1), (677, 5), (678, 1), (679, 5), (680, 15), (681, 1), (682, 23), (683, 3), (684, 3), (685, 5), (686, 5), (687, 3), (688, 17), (689, 3), (690, 1), (691, 5), (692, 9), (693, 7), (694, 7), (695, 9), (696, 1), (697, 5), (698, 3), (699, 1), (700, 25), (701, 15), (702, 3), (703, 1), (704, 3), (705, 3), (706, 7), (707, 23), (708, 7), (709, 1), (710, 9), (711, 1), (712, 5), (713, 3), (714, 19), (715, 7), (716, 15), (717, 3), (718, 1), (719, 5), (720, 1), (721, 7), (722, 3), (723, 3), (724, 1), (725, 3), (726, 9), (727, 29), (728, 9), (729, 3), (730, 1), (731, 11), (732, 5), (733, 1), (734, 3), (735, 5), (736, 5), (737, 3), (738, 13), (739, 1), (740, 3), (741, 1), (742, 13), (743, 41), (744, 7), (745, 7), (746, 5), (747, 5), (748, 1), (749, 9)]

set_option maxRecDepth 1000000 in
theorem table3_check : allEntries table3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table3_cov : table3.map Prod.fst = List.range' 500 250 := by decide +kernel

def table4 : List Entry := [(750, 3), (751, 1), (752, 45), (753, 1), (754, 1), (755, 3), (756, 19), (757, 29), (758, 11), (759, 3), (760, 7), (761, 11), (762, 9), (763, 23), (764, 29), (765, 1), (766, 7), (767, 3), (768, 1), (769, 1), (770, 5), (771, 17), (772, 13), (773, 17), (774, 3), (775, 13), (776, 5), (777, 5), (778, 1), (779, 15), (780, 3), (781, 5), (782, 3), (783, 3), (784, 7), (785, 3), (786, 5), (787, 29), (788, 3), (789, 1), (790, 1), (791, 5), (792, 3), (793, 7), (794, 3), (795, 1), (796, 1), (797, 15), (798, 9), (799, 1), (800, 9), (801, 7), (802, 5), (803, 27), (804, 21), (805, 41), (806, 21), (807, 13), (808, 7), (809, 9), (810, 5), (811, 1), (812, 5), (813, 1), (814, 5), (815, 15), (816, 1), (817, 5), (818, 3), (819, 9), (820, 5), (821, 5), (822, 23), (823, 1), (824, 3), (825, 1), (826, 11), (827, 5), (828, 1), (829, 1), (830, 15), (831, 1), (832, 19), (833, 9), (834, 1), (835, 1), (836, 11), (837, 3), (838, 1), (839, 3), (840, 5), (841, 1), (842, 5), (843, 21), (844, 7), (845, 5), (846, 1), (847, 5), (848, 3), (849, 7), (850, 1), (851, 5), (852, 3), (853, 11), (854, 5), (855, 5), (856, 5), (857, 3), (858, 3), (859, 11), (860, 9), (861, 5), (862, 5), (863, 3), (864, 1), (865, 1), (866, 5), (867, 9), (868, 11), (869, 3), (870, 3), (871, 1), (872, 3), (873, 1), (874, 5), (875, 5), (876, 1), (877, 13), (878, 9), (879, 3), (880, 1), (881, 9), (882, 9), (883, 1), (884, 3), (885, 1), (886, 5), (887, 3), (888, 1), (889, 5), (890, 3), (891, 1), (892, 25), (893, 3), (894, 1), (895, 5), (896, 27), (897, 43), (898, 13), (899, 9), (900, 1), (901, 19), (902, 15), (903, 7), (904, 1), (905, 3), (906, 1), (907, 5), (908, 9), (909, 1), (910, 7), (911, 17), (912, 9), (913, 1), (914, 11), (915, 5), (916, 1), (917, 5), (918, 3), (919, 5), (920, 21), (921, 1), (922, 13), (923, 11), (924, 5), (925, 7), (926, 17), (927, 43), (928, 1), (929, 9), (930, 1), (931, 5), (932, 15), (933, 1), (934, 11), (935, 3), (936, 9), (937, 5), (938, 9), (939, 17), (940, 1), (941, 11), (942, 13), (943, 1), (944, 3), (945, 9), (946, 5), (947, 3), (948, 3), (949, 1), (950, 3), (951, 5), (952, 5), (953, 21), (954, 1), (955, 7), (956, 5), (957, 5), (958, 13), (959, 9), (960, 1), (961, 1), (962, 3), (963, 7), (964, 1), (965, 3), (966, 7), (967, 35), (968, 9), (969, 3), (970, 17), (971, 9), (972, 13), (973, 7), (974, 17), (975, 1), (976, 1), (977, 3), (978, 1), (979, 1), (980, 9), (981, 1), (982, 5), (983, 17), (984, 1), (985, 1), (986, 5), (987, 9), (988, 7), (989, 3), (990, 1), (991, 19), (992, 5), (993, 3), (994, 5), (995, 5), (996, 7), (997, 13), (998, 9), (999, 1)]

set_option maxRecDepth 1000000 in
theorem table4_check : allEntries table4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table4_cov : table4.map Prod.fst = List.range' 750 250 := by decide +kernel

theorem finite_range {n : ℕ} (hlo : 4 ≤ n) (heven : Even n)
    (hhi : n ≤ 2002) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧
      ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
  obtain ⟨i, hi⟩ := heven
  have hi1000 : i < 1002 := by omega
  have hni : n = 4 + 2 * (i - 2) := by omega
  rw [hni]
  rcases Nat.lt_or_ge (i - 2) 250 with h | h
  · exact conclusion_of_mem table1_check table1_cov (by omega) (by omega)
  rcases Nat.lt_or_ge (i - 2) 500 with h2 | h2
  · exact conclusion_of_mem table2_check table2_cov (by omega) (by omega)
  rcases Nat.lt_or_ge (i - 2) 750 with h3 | h3
  · exact conclusion_of_mem table3_check table3_cov (by omega) (by omega)
  · exact conclusion_of_mem table4_check table4_cov (by omega) (by omega)

theorem criterion {n : ℕ} (hlo : 4 ≤ n)
    (hp : Nat.Prime (2 * n - 1)) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧
      ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
  have h : n + 1 * (n - 1) = 2 * n - 1 := by omega
  exact pair_witness (a := 1) (by omega) (by omega) (by omega) (by rwa [h])

theorem necessary_of_witness {n : ℕ} {s : Finset ℕ}
    (hlo : 4 ≤ n) (heven : Even n)
    (hpos : ∀ x ∈ s, 0 < x) (hsum : ∑ x ∈ s, x = n)
    (hp : Nat.Prime (n + ∏ x ∈ s, x)) :
    (∀ x ∈ s, Odd x) ∧ s.Nonempty ∧ 2 ≤ s.card := by
  have hprod_pos : 0 < ∏ x ∈ s, x :=
    Finset.prod_pos (fun x hx => hpos x hx)
  have hprime_gt : 2 < n + ∏ x ∈ s, x := by omega
  have hodd : ∀ x ∈ s, Odd x := by
    intro x hx
    by_contra hnot
    have hxeven : Even x := Nat.not_odd_iff_even.mp hnot
    have hdvd : 2 ∣ n + ∏ x ∈ s, x := by
      obtain ⟨k, hk⟩ := heven
      obtain ⟨m, hm⟩ := hxeven
      have hxdvd : x ∣ ∏ y ∈ s, y := Finset.dvd_prod_of_mem _ hx
      obtain ⟨t, ht⟩ := hxdvd
      exact ⟨k + m * t, by rw [hk, ht, hm]; ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hnonempty : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hsum
    omega
  have hcard : 2 ≤ s.card := by
    by_contra hlt
    have hcard1 : s.card = 1 := by
      have := Finset.card_pos.mpr hnonempty
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    subst hx
    simp at hsum
    simp [hsum] at hp
    have hdvd : 2 ∣ n + n := ⟨n, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  exact ⟨hodd, hnonempty, hcard⟩

theorem h2_subcase {n : ℕ} (hlo : 4 ≤ n) (heven : Even n)
    (hhi : n ≤ 2002) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧
      ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) :=
  finite_range hlo heven hhi

#print axioms finite_range
#print axioms criterion
#print axioms necessary_of_witness
#print axioms h2_subcase
#print axioms table1_check
#print axioms table1_cov

end OeisA401145H2
