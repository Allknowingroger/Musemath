import Mathlib.Tactic

/-!
# OeisA227923.conjecture_4.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated step H2: for every `n` with
`1151 < n` and `n > 1`, there exist
`x y` with `0 < x`, `0 < y`, `x + y = n`,
and `6 * x - 1`, `12 * x - 1`, `6 * y - 1`,
`6 * y + 5` all prime.
Genuine-solve steer: eight scout batches;
structural candidates (mo-243771
factorial/Wilson residues, mse-5097283
Diophantine approximation, oeis-a227282
prime arithmetic progression primorial
bound, oeis-a230261 sexy-prime/quartic
split) analysed/searched with no
elementary full proof. Honestly
non-progress subcases:

* conclusion for `1151 < n ≤ 2151`, by a
  1000-entry witness table `(i, x)`,
  `n = 1152 + i`, `y = n - x`, in four
  chunks of 250, kernel-checked validity
  and coverage; primality by own
  trial-division test (divisors `2..138`,
  soundness proved), max witness
  `x = 872`;
* criterion: `6 * n - 7` and `6 * n - 1`
  prime (take `x = 1`, `y = n - 1`);
* necessary conditions on any witnesses
  `x, y` for `1151 < n`: `x < n` and `y < n`.

`n > 2151` outside the criterion and the
full H2 are untouched. Explicitly
non-progress. Trial-division machinery
adapted from my own earlier entry
oeis-a047949.R1.H2 (entry 330).
No `sorry`/`native_decide` (words in comment only).
-/

namespace A227923H2

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 137)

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
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 19044)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 138 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 137 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 137).Pairwise (· ≤ ·) := by decide
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Certificate entry `(i, x)` for `n = 1152 + i`. -/
abbrev Entry := ℕ × ℕ

def entryOk (e : Entry) : Bool :=
  decide (e.1 < 1000) && decide (0 < e.2) &&
    decide (e.2 < 1152) &&
    isPrimeBool (6 * e.2 - 1) &&
    isPrimeBool (12 * e.2 - 1) &&
    isPrimeBool (6 * (1152 + e.1 - e.2) - 1) &&
    isPrimeBool (6 * (1152 + e.1 - e.2) + 5)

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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1152 + e.1 ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  obtain ⟨h, h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1' : e.1 < 1000 := of_decide_eq_true h1
  have h2' : 0 < e.2 := of_decide_eq_true h2
  have h3' : e.2 < 1152 := of_decide_eq_true h3
  refine ⟨e.2, 1152 + e.1 - e.2, h2', by omega, by omega,
    prime_of_isPrimeBool (by omega) h4,
    prime_of_isPrimeBool (by omega) h5,
    prime_of_isPrimeBool (by omega) h6,
    prime_of_isPrimeBool (by omega) h7⟩

def table1 : List Entry := [(0, 9), (1, 1), (2, 2), (3, 172), (4, 4), (5, 5), (6, 14), (7, 7), (8, 22), (9, 9), (10, 19), (11, 1), (12, 1), (13, 2), (14, 4), (15, 4), (16, 5), (17, 7), (18, 1), (19, 2), (20, 9), (21, 4), (22, 5), (23, 32), (24, 7), (25, 14), (26, 9), (27, 70), (28, 42), (29, 19), (30, 19), (31, 14), (32, 15), (33, 1), (34, 2), (35, 49), (36, 1), (37, 2), (38, 47), (39, 4), (40, 5), (41, 9), (42, 7), (43, 32), (44, 9), (45, 399), (46, 14), (47, 1), (48, 2), (49, 14), (50, 4), (51, 5), (52, 42), (53, 7), (54, 19), (55, 9), (56, 39), (57, 1), (58, 2), (59, 42), (60, 4), (61, 5), (62, 30), (63, 7), (64, 29), (65, 9), (66, 49), (67, 32), (68, 22), (69, 127), (70, 14), (71, 15), (72, 40), (73, 82), (74, 39), (75, 19), (76, 30), (77, 42), (78, 22), (79, 47), (80, 70), (81, 49), (82, 47), (83, 72), (84, 49), (85, 29), (86, 30), (87, 70), (88, 32), (89, 72), (90, 99), (91, 1), (92, 2), (93, 47), (94, 4), (95, 5), (96, 1), (97, 2), (98, 42), (99, 4), (100, 5), (101, 109), (102, 1), (103, 1), (104, 2), (105, 4), (106, 1), (107, 2), (108, 7), (109, 4), (110, 5), (111, 9), (112, 1), (113, 1), (114, 2), (115, 4), (116, 4), (117, 5), (118, 7), (119, 7), (120, 9), (121, 9), (122, 32), (123, 1), (124, 2), (125, 14), (126, 4), (127, 5), (128, 72), (129, 7), (130, 19), (131, 9), (132, 30), (133, 22), (134, 22), (135, 30), (136, 14), (137, 15), (138, 82), (139, 49), (140, 29), (141, 19), (142, 30), (143, 32), (144, 22), (145, 40), (146, 114), (147, 42), (148, 47), (149, 47), (150, 39), (151, 29), (152, 1), (153, 1), (154, 2), (155, 4), (156, 4), (157, 5), (158, 7), (159, 7), (160, 9), (161, 9), (162, 1), (163, 2), (164, 42), (165, 4), (166, 1), (167, 2), (168, 7), (169, 4), (170, 5), (171, 19), (172, 7), (173, 22), (174, 9), (175, 14), (176, 15), (177, 72), (178, 322), (179, 14), (180, 15), (181, 29), (182, 30), (183, 22), (184, 19), (185, 74), (186, 74), (187, 22), (188, 357), (189, 99), (190, 29), (191, 30), (192, 40), (193, 32), (194, 29), (195, 30), (196, 1), (197, 1), (198, 2), (199, 4), (200, 4), (201, 1), (202, 1), (203, 2), (204, 4), (205, 4), (206, 5), (207, 7), (208, 7), (209, 9), (210, 9), (211, 15), (212, 47), (213, 322), (214, 14), (215, 14), (216, 15), (217, 22), (218, 22), (219, 19), (220, 19), (221, 1), (222, 1), (223, 2), (224, 4), (225, 4), (226, 5), (227, 7), (228, 7), (229, 9), (230, 9), (231, 1), (232, 2), (233, 32), (234, 4), (235, 5), (236, 15), (237, 7), (238, 42), (239, 9), (240, 19), (241, 40), (242, 22), (243, 1), (244, 2), (245, 15), (246, 4), (247, 5), (248, 47), (249, 7)]

set_option maxRecDepth 1000000 in
theorem table1_check : allEntries table1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov : table1.map Prod.fst = List.range' 0 250 := by decide +kernel

def table2 : List Entry := [(250, 29), (251, 9), (252, 22), (253, 1), (254, 2), (255, 60), (256, 4), (257, 5), (258, 107), (259, 7), (260, 30), (261, 9), (262, 32), (263, 42), (264, 22), (265, 70), (266, 14), (267, 15), (268, 47), (269, 39), (270, 40), (271, 19), (272, 1), (273, 2), (274, 22), (275, 4), (276, 5), (277, 47), (278, 7), (279, 49), (280, 9), (281, 29), (282, 30), (283, 82), (284, 32), (285, 14), (286, 15), (287, 135), (288, 127), (289, 47), (290, 19), (291, 39), (292, 40), (293, 1), (294, 2), (295, 74), (296, 4), (297, 5), (298, 1), (299, 2), (300, 29), (301, 4), (302, 5), (303, 32), (304, 7), (305, 85), (306, 1), (307, 1), (308, 2), (309, 4), (310, 4), (311, 5), (312, 7), (313, 7), (314, 9), (315, 9), (316, 19), (317, 152), (318, 47), (319, 14), (320, 14), (321, 1), (322, 2), (323, 127), (324, 4), (325, 5), (326, 1), (327, 2), (328, 22), (329, 4), (330, 5), (331, 39), (332, 7), (333, 172), (334, 9), (335, 15), (336, 30), (337, 32), (338, 32), (339, 14), (340, 15), (341, 49), (342, 22), (343, 1), (344, 2), (345, 39), (346, 4), (347, 5), (348, 42), (349, 7), (350, 30), (351, 9), (352, 32), (353, 47), (354, 29), (355, 30), (356, 14), (357, 15), (358, 247), (359, 39), (360, 40), (361, 19), (362, 42), (363, 252), (364, 22), (365, 40), (366, 60), (367, 42), (368, 172), (369, 49), (370, 99), (371, 29), (372, 30), (373, 152), (374, 32), (375, 70), (376, 70), (377, 72), (378, 72), (379, 74), (380, 60), (381, 39), (382, 40), (383, 1), (384, 2), (385, 60), (386, 1), (387, 2), (388, 82), (389, 4), (390, 5), (391, 9), (392, 7), (393, 172), (394, 9), (395, 70), (396, 14), (397, 15), (398, 127), (399, 14), (400, 15), (401, 19), (402, 60), (403, 242), (404, 19), (405, 85), (406, 109), (407, 22), (408, 247), (409, 392), (410, 85), (411, 1), (412, 2), (413, 107), (414, 4), (415, 5), (416, 74), (417, 7), (418, 1), (419, 2), (420, 114), (421, 1), (422, 2), (423, 152), (424, 4), (425, 5), (426, 1), (427, 1), (428, 1), (429, 2), (430, 4), (431, 1), (432, 2), (433, 7), (434, 4), (435, 5), (436, 9), (437, 7), (438, 1), (439, 2), (440, 14), (441, 4), (442, 5), (443, 172), (444, 7), (445, 15), (446, 9), (447, 22), (448, 22), (449, 19), (450, 30), (451, 14), (452, 15), (453, 1), (454, 2), (455, 29), (456, 4), (457, 5), (458, 32), (459, 7), (460, 30), (461, 9), (462, 32), (463, 242), (464, 39), (465, 39), (466, 14), (467, 15), (468, 42), (469, 32), (470, 40), (471, 19), (472, 42), (473, 1), (474, 2), (475, 49), (476, 4), (477, 5), (478, 172), (479, 7), (480, 60), (481, 9), (482, 30), (483, 322), (484, 32), (485, 60), (486, 14), (487, 15), (488, 1), (489, 2), (490, 60), (491, 1), (492, 2), (493, 392), (494, 4), (495, 5), (496, 9), (497, 7), (498, 72), (499, 9)]

set_option maxRecDepth 1000000 in
theorem table2_check : allEntries table2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_cov : table2.map Prod.fst = List.range' 250 250 := by decide +kernel

def table3 : List Entry := [(500, 70), (501, 14), (502, 15), (503, 1), (504, 2), (505, 15), (506, 4), (507, 5), (508, 82), (509, 7), (510, 85), (511, 9), (512, 22), (513, 242), (514, 42), (515, 85), (516, 14), (517, 15), (518, 247), (519, 29), (520, 30), (521, 19), (522, 32), (523, 252), (524, 22), (525, 99), (526, 1), (527, 2), (528, 627), (529, 4), (530, 5), (531, 29), (532, 7), (533, 107), (534, 9), (535, 109), (536, 49), (537, 47), (538, 1), (539, 2), (540, 15), (541, 4), (542, 5), (543, 1), (544, 2), (545, 120), (546, 4), (547, 5), (548, 242), (549, 7), (550, 60), (551, 9), (552, 15), (553, 127), (554, 29), (555, 30), (556, 14), (557, 1), (558, 1), (559, 2), (560, 4), (561, 4), (562, 5), (563, 7), (564, 7), (565, 9), (566, 9), (567, 30), (568, 457), (569, 32), (570, 14), (571, 1), (572, 1), (573, 2), (574, 4), (575, 4), (576, 5), (577, 7), (578, 7), (579, 9), (580, 9), (581, 39), (582, 40), (583, 702), (584, 14), (585, 14), (586, 15), (587, 1), (588, 2), (589, 19), (590, 4), (591, 5), (592, 1), (593, 2), (594, 107), (595, 4), (596, 5), (597, 40), (598, 7), (599, 29), (600, 9), (601, 15), (602, 32), (603, 32), (604, 47), (605, 14), (606, 15), (607, 70), (608, 22), (609, 39), (610, 19), (611, 40), (612, 42), (613, 22), (614, 72), (615, 29), (616, 1), (617, 1), (618, 2), (619, 4), (620, 4), (621, 5), (622, 7), (623, 7), (624, 9), (625, 9), (626, 40), (627, 70), (628, 42), (629, 14), (630, 14), (631, 15), (632, 107), (633, 42), (634, 19), (635, 19), (636, 99), (637, 22), (638, 1), (639, 2), (640, 49), (641, 4), (642, 5), (643, 72), (644, 7), (645, 29), (646, 9), (647, 32), (648, 32), (649, 107), (650, 240), (651, 14), (652, 15), (653, 82), (654, 39), (655, 39), (656, 19), (657, 1), (658, 1), (659, 2), (660, 4), (661, 4), (662, 5), (663, 1), (664, 2), (665, 9), (666, 4), (667, 5), (668, 82), (669, 7), (670, 14), (671, 9), (672, 15), (673, 82), (674, 172), (675, 19), (676, 14), (677, 15), (678, 1), (679, 2), (680, 109), (681, 4), (682, 5), (683, 127), (684, 7), (685, 29), (686, 9), (687, 30), (688, 32), (689, 32), (690, 74), (691, 14), (692, 15), (693, 107), (694, 32), (695, 39), (696, 19), (697, 1), (698, 2), (699, 22), (700, 4), (701, 5), (702, 40), (703, 7), (704, 42), (705, 9), (706, 29), (707, 30), (708, 152), (709, 32), (710, 14), (711, 1), (712, 2), (713, 127), (714, 4), (715, 5), (716, 39), (717, 7), (718, 22), (719, 9), (720, 400), (721, 135), (722, 60), (723, 107), (724, 14), (725, 15), (726, 30), (727, 70), (728, 1), (729, 2), (730, 74), (731, 4), (732, 5), (733, 582), (734, 7), (735, 39), (736, 9), (737, 60), (738, 42), (739, 29), (740, 30), (741, 14), (742, 15), (743, 47), (744, 82), (745, 49), (746, 19), (747, 70), (748, 1), (749, 2)]

set_option maxRecDepth 1000000 in
theorem table3_check : allEntries table3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table3_cov : table3.map Prod.fst = List.range' 500 250 := by decide +kernel

def table4 : List Entry := [(750, 40), (751, 4), (752, 5), (753, 642), (754, 7), (755, 99), (756, 9), (757, 30), (758, 172), (759, 32), (760, 169), (761, 14), (762, 15), (763, 1), (764, 2), (765, 109), (766, 4), (767, 5), (768, 72), (769, 7), (770, 60), (771, 9), (772, 110), (773, 872), (774, 47), (775, 159), (776, 14), (777, 15), (778, 82), (779, 32), (780, 70), (781, 19), (782, 72), (783, 127), (784, 22), (785, 169), (786, 39), (787, 40), (788, 172), (789, 42), (790, 175), (791, 29), (792, 30), (793, 642), (794, 32), (795, 85), (796, 49), (797, 70), (798, 242), (799, 72), (800, 184), (801, 39), (802, 40), (803, 107), (804, 42), (805, 109), (806, 110), (807, 60), (808, 152), (809, 47), (810, 114), (811, 49), (812, 1), (813, 1), (814, 2), (815, 4), (816, 1), (817, 1), (818, 2), (819, 4), (820, 4), (821, 5), (822, 7), (823, 7), (824, 9), (825, 9), (826, 14), (827, 15), (828, 172), (829, 14), (830, 14), (831, 15), (832, 1), (833, 1), (834, 2), (835, 4), (836, 4), (837, 1), (838, 1), (839, 2), (840, 4), (841, 4), (842, 5), (843, 7), (844, 7), (845, 9), (846, 1), (847, 2), (848, 32), (849, 4), (850, 5), (851, 14), (852, 7), (853, 22), (854, 9), (855, 19), (856, 19), (857, 42), (858, 22), (859, 14), (860, 15), (861, 29), (862, 30), (863, 32), (864, 19), (865, 29), (866, 1), (867, 1), (868, 1), (869, 2), (870, 4), (871, 4), (872, 5), (873, 1), (874, 2), (875, 9), (876, 4), (877, 5), (878, 42), (879, 7), (880, 14), (881, 9), (882, 1), (883, 2), (884, 19), (885, 4), (886, 5), (887, 15), (888, 7), (889, 22), (890, 9), (891, 19), (892, 47), (893, 1), (894, 2), (895, 14), (896, 4), (897, 5), (898, 32), (899, 7), (900, 19), (901, 9), (902, 30), (903, 1), (904, 2), (905, 39), (906, 4), (907, 5), (908, 42), (909, 7), (910, 29), (911, 9), (912, 40), (913, 32), (914, 22), (915, 49), (916, 14), (917, 15), (918, 82), (919, 47), (920, 39), (921, 19), (922, 30), (923, 42), (924, 22), (925, 60), (926, 60), (927, 60), (928, 1), (929, 2), (930, 49), (931, 1), (932, 1), (933, 2), (934, 4), (935, 4), (936, 5), (937, 7), (938, 7), (939, 9), (940, 9), (941, 14), (942, 15), (943, 107), (944, 14), (945, 14), (946, 15), (947, 82), (948, 82), (949, 19), (950, 19), (951, 49), (952, 22), (953, 22), (954, 82), (955, 74), (956, 1), (957, 1), (958, 1), (959, 2), (960, 4), (961, 4), (962, 5), (963, 7), (964, 7), (965, 9), (966, 9), (967, 40), (968, 152), (969, 14), (970, 14), (971, 14), (972, 15), (973, 42), (974, 19), (975, 19), (976, 19), (977, 22), (978, 22), (979, 22), (980, 49), (981, 109), (982, 110), (983, 152), (984, 29), (985, 29), (986, 29), (987, 30), (988, 32), (989, 32), (990, 60), (991, 60), (992, 120), (993, 127), (994, 39), (995, 39), (996, 39), (997, 40), (998, 1), (999, 2)]

set_option maxRecDepth 1000000 in
theorem table4_check : allEntries table4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table4_cov : table4.map Prod.fst = List.range' 750 250 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem finite_range {n : ℕ} (hn : 1151 < n) (hle : n ≤ 2151) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  set i := n - 1152 with hi
  have hn_eq : n = 1152 + i := by omega
  have hi1000 : i < 1000 := by omega
  rw [hn_eq]
  by_cases h1 : i < 250
  ·
    have hmem : i ∈ table1.map Prod.fst := by
      rw [table1_cov]; simp only [List.mem_range']
      exact ⟨i - 0, by omega, by omega⟩
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    have hcon := conclusion_of_entryOk (entryOk_of_mem table1_check he)
    rwa [he1] at hcon
  by_cases h2 : i < 500
  ·
    have hmem : i ∈ table2.map Prod.fst := by
      rw [table2_cov]; simp only [List.mem_range']
      exact ⟨i - 250, by omega, by omega⟩
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    have hcon := conclusion_of_entryOk (entryOk_of_mem table2_check he)
    rwa [he1] at hcon
  by_cases h3 : i < 750
  ·
    have hmem : i ∈ table3.map Prod.fst := by
      rw [table3_cov]; simp only [List.mem_range']
      exact ⟨i - 500, by omega, by omega⟩
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    have hcon := conclusion_of_entryOk (entryOk_of_mem table3_check he)
    rwa [he1] at hcon
  ·
    have hmem : i ∈ table4.map Prod.fst := by
      rw [table4_cov]; simp only [List.mem_range']
      exact ⟨i - 750, by omega, by omega⟩
    obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
    have hcon := conclusion_of_entryOk (entryOk_of_mem table4_check he)
    rwa [he1] at hcon

theorem criterion {n : ℕ} (hn : 1151 < n)
    (h1 : Nat.Prime (6 * n - 7)) (h2 : Nat.Prime (6 * n - 1)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨1, n - 1, by omega, by omega, by omega,
    by norm_num, by norm_num, ?_, ?_⟩
  · have he : 6 * (n - 1) - 1 = 6 * n - 7 := by omega
    rw [he]; exact h1
  · have he : 6 * (n - 1) + 5 = 6 * n - 1 := by omega
    rw [he]; exact h2

theorem necessary_of_witness {n x y : ℕ} (hn : 1151 < n)
    (hx : 0 < x) (hy : 0 < y) (hsum : x + y = n)
    (_h1 : (6 * x - 1).Prime) (_h2 : (12 * x - 1).Prime)
    (_h3 : (6 * y - 1).Prime) (_h4 : (6 * y + 5).Prime) :
    x < n ∧ y < n := by omega

theorem h2_subcase {n : ℕ} (hn : 1151 < n) (_hn1 : n > 1)
    (hle : n ≤ 2151) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  finite_range hn hle

end A227923H2

#print axioms A227923H2.finite_range
#print axioms A227923H2.criterion
#print axioms A227923H2.necessary_of_witness
#print axioms A227923H2.h2_subcase
#print axioms A227923H2.table1_check
#print axioms A227923H2.table1_cov
