import Mathlib.Tactic

/-!
# Erdos49.erdos_49.variants.primes_maximal.R2.H1 — subcases (explicitly non-progress)

Stated H1: for prime `p`, there is a prime `q`
with `(p ^ 2).totient < q < p ^ 2`.
Bounded audit found no elementary full proof
(prime-gap strength).  Chosen under the user's
2026-12-23 easy-problem steer as a stored
fallback after the scout cap was reached with
no easy candidate.  Honestly non-progress
subcases:

* conclusion for every prime `p ≤ 1000`, by a
  1001-entry certificate table over `p = 0..1000`
  in eleven chunks of at most 100, kernel-checked
  validity and coverage (dummy entries certify
  `p < 2` or a proper divisor of `p`; witness
  entries give `q`); primality of `q` by an own
  trial-division test (divisors `2..1000`,
  soundness proved);
* criteria: `p ^ 2 - 1` prime, or `p ^ 2 - 2`
  prime, gives the conclusion for prime `p`;
* necessary conditions on any witness.

Prime `p > 1000` outside the criteria and the
full H1 are untouched.  Explicitly
non-progress.  Definitions standard
(`Nat.Prime`, `Nat.totient`).
Trial-division machinery adapted from my own
earlier entry oeis-a387947.R2.H1.
No `sorry`/`native_decide` (words in comment only).
maxRecDepth/maxHeartbeats and decide +kernel disclosed.
-/

namespace Erdos49Sub

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 999)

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
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 1000000)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 1000 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 999 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 999).Pairwise (· ≤ ·) := List.pairwise_le_range' 1
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Certificate entry `(p, tag, q, d)`. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ

def entryOk (e : Entry) : Bool :=
  if e.1 < 2 then true
  else if e.2.1 = 0 then
    decide (1 < e.2.2.2) && decide (e.2.2.2 < e.1) &&
      decide (e.1 % e.2.2.2 = 0)
  else
    decide (e.2.1 = 1) && isPrimeBool e.2.2.1 &&
      decide (e.1 * (e.1 - 1) < e.2.2.1) &&
      decide (e.2.2.1 < e.1 * e.1)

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

def table1 : List Entry :=
  [(0,0,0,0), (1,0,0,0), (2,1,3,0), (3,1,7,0), (4,0,0,2), (5,1,23,0), (6,0,0,2), (7,1,47,0), (8,0,0,2), (9,0,0,3), (10,0,0,2), (11,1,113,0), (12,0,0,2), (13,1,167,0), (14,0,0,2), (15,0,0,3), (16,0,0,2), (17,1,283,0), (18,0,0,2), (19,1,359,0), (20,0,0,2), (21,0,0,3), (22,0,0,2), (23,1,523,0), (24,0,0,2), (25,0,0,5), (26,0,0,2), (27,0,0,3), (28,0,0,2), (29,1,839,0), (30,0,0,2), (31,1,953,0), (32,0,0,2), (33,0,0,3), (34,0,0,2), (35,0,0,5), (36,0,0,2), (37,1,1367,0), (38,0,0,2), (39,0,0,3), (40,0,0,2), (41,1,1669,0), (42,0,0,2), (43,1,1847,0), (44,0,0,2), (45,0,0,3), (46,0,0,2), (47,1,2207,0), (48,0,0,2), (49,0,0,7), (50,0,0,2), (51,0,0,3), (52,0,0,2), (53,1,2803,0), (54,0,0,2), (55,0,0,5), (56,0,0,2), (57,0,0,3), (58,0,0,2), (59,1,3469,0), (60,0,0,2), (61,1,3719,0), (62,0,0,2), (63,0,0,3), (64,0,0,2), (65,0,0,5), (66,0,0,2), (67,1,4483,0), (68,0,0,2), (69,0,0,3), (70,0,0,2), (71,1,5039,0), (72,0,0,2), (73,1,5323,0), (74,0,0,2), (75,0,0,3), (76,0,0,2), (77,0,0,7), (78,0,0,2), (79,1,6229,0), (80,0,0,2), (81,0,0,3), (82,0,0,2), (83,1,6883,0), (84,0,0,2), (85,0,0,5), (86,0,0,2), (87,0,0,3), (88,0,0,2), (89,1,7919,0), (90,0,0,2), (91,0,0,7), (92,0,0,2), (93,0,0,3), (94,0,0,2), (95,0,0,5), (96,0,0,2), (97,1,9403,0), (98,0,0,2), (99,0,0,3)]

def table2 : List Entry :=
  [(100,0,0,2), (101,1,10193,0), (102,0,0,2), (103,1,10607,0), (104,0,0,2), (105,0,0,3), (106,0,0,2), (107,1,11447,0), (108,0,0,2), (109,1,11867,0), (110,0,0,2), (111,0,0,3), (112,0,0,2), (113,1,12763,0), (114,0,0,2), (115,0,0,5), (116,0,0,2), (117,0,0,3), (118,0,0,2), (119,0,0,7), (120,0,0,2), (121,0,0,11), (122,0,0,2), (123,0,0,3), (124,0,0,2), (125,0,0,5), (126,0,0,2), (127,1,16127,0), (128,0,0,2), (129,0,0,3), (130,0,0,2), (131,1,17159,0), (132,0,0,2), (133,0,0,7), (134,0,0,2), (135,0,0,3), (136,0,0,2), (137,1,18757,0), (138,0,0,2), (139,1,19319,0), (140,0,0,2), (141,0,0,3), (142,0,0,2), (143,0,0,11), (144,0,0,2), (145,0,0,5), (146,0,0,2), (147,0,0,3), (148,0,0,2), (149,1,22193,0), (150,0,0,2), (151,1,22787,0), (152,0,0,2), (153,0,0,3), (154,0,0,2), (155,0,0,5), (156,0,0,2), (157,1,24631,0), (158,0,0,2), (159,0,0,3), (160,0,0,2), (161,0,0,7), (162,0,0,2), (163,1,26561,0), (164,0,0,2), (165,0,0,3), (166,0,0,2), (167,1,27883,0), (168,0,0,2), (169,0,0,13), (170,0,0,2), (171,0,0,3), (172,0,0,2), (173,1,29927,0), (174,0,0,2), (175,0,0,5), (176,0,0,2), (177,0,0,3), (178,0,0,2), (179,1,32029,0), (180,0,0,2), (181,1,32749,0), (182,0,0,2), (183,0,0,3), (184,0,0,2), (185,0,0,5), (186,0,0,2), (187,0,0,11), (188,0,0,2), (189,0,0,3), (190,0,0,2), (191,1,36479,0), (192,0,0,2), (193,1,37243,0), (194,0,0,2), (195,0,0,3), (196,0,0,2), (197,1,38803,0), (198,0,0,2), (199,1,39581,0)]

def table3 : List Entry :=
  [(200,0,0,2), (201,0,0,3), (202,0,0,2), (203,0,0,7), (204,0,0,2), (205,0,0,5), (206,0,0,2), (207,0,0,3), (208,0,0,2), (209,0,0,11), (210,0,0,2), (211,1,44519,0), (212,0,0,2), (213,0,0,3), (214,0,0,2), (215,0,0,5), (216,0,0,2), (217,0,0,7), (218,0,0,2), (219,0,0,3), (220,0,0,2), (221,0,0,13), (222,0,0,2), (223,1,49727,0), (224,0,0,2), (225,0,0,3), (226,0,0,2), (227,1,51521,0), (228,0,0,2), (229,1,52433,0), (230,0,0,2), (231,0,0,3), (232,0,0,2), (233,1,54287,0), (234,0,0,2), (235,0,0,5), (236,0,0,2), (237,0,0,3), (238,0,0,2), (239,1,57119,0), (240,0,0,2), (241,1,58073,0), (242,0,0,2), (243,0,0,3), (244,0,0,2), (245,0,0,5), (246,0,0,2), (247,0,0,13), (248,0,0,2), (249,0,0,3), (250,0,0,2), (251,1,62989,0), (252,0,0,2), (253,0,0,11), (254,0,0,2), (255,0,0,3), (256,0,0,2), (257,1,66047,0), (258,0,0,2), (259,0,0,7), (260,0,0,2), (261,0,0,3), (262,0,0,2), (263,1,69163,0), (264,0,0,2), (265,0,0,5), (266,0,0,2), (267,0,0,3), (268,0,0,2), (269,1,72353,0), (270,0,0,2), (271,1,73433,0), (272,0,0,2), (273,0,0,3), (274,0,0,2), (275,0,0,5), (276,0,0,2), (277,1,76717,0), (278,0,0,2), (279,0,0,3), (280,0,0,2), (281,1,78941,0), (282,0,0,2), (283,1,80077,0), (284,0,0,2), (285,0,0,3), (286,0,0,2), (287,0,0,7), (288,0,0,2), (289,0,0,17), (290,0,0,2), (291,0,0,3), (292,0,0,2), (293,1,85847,0), (294,0,0,2), (295,0,0,5), (296,0,0,2), (297,0,0,3), (298,0,0,2), (299,0,0,13)]

def table4 : List Entry :=
  [(300,0,0,2), (301,0,0,7), (302,0,0,2), (303,0,0,3), (304,0,0,2), (305,0,0,5), (306,0,0,2), (307,1,94229,0), (308,0,0,2), (309,0,0,3), (310,0,0,2), (311,1,96703,0), (312,0,0,2), (313,1,97967,0), (314,0,0,2), (315,0,0,3), (316,0,0,2), (317,1,100483,0), (318,0,0,2), (319,0,0,11), (320,0,0,2), (321,0,0,3), (322,0,0,2), (323,0,0,17), (324,0,0,2), (325,0,0,5), (326,0,0,2), (327,0,0,3), (328,0,0,2), (329,0,0,7), (330,0,0,2), (331,1,109547,0), (332,0,0,2), (333,0,0,3), (334,0,0,2), (335,0,0,5), (336,0,0,2), (337,1,113567,0), (338,0,0,2), (339,0,0,3), (340,0,0,2), (341,0,0,11), (342,0,0,2), (343,0,0,7), (344,0,0,2), (345,0,0,3), (346,0,0,2), (347,1,120401,0), (348,0,0,2), (349,1,121789,0), (350,0,0,2), (351,0,0,3), (352,0,0,2), (353,1,124601,0), (354,0,0,2), (355,0,0,5), (356,0,0,2), (357,0,0,3), (358,0,0,2), (359,1,128879,0), (360,0,0,2), (361,0,0,19), (362,0,0,2), (363,0,0,3), (364,0,0,2), (365,0,0,5), (366,0,0,2), (367,1,134683,0), (368,0,0,2), (369,0,0,3), (370,0,0,2), (371,0,0,7), (372,0,0,2), (373,1,139123,0), (374,0,0,2), (375,0,0,3), (376,0,0,2), (377,0,0,13), (378,0,0,2), (379,1,143629,0), (380,0,0,2), (381,0,0,3), (382,0,0,2), (383,1,146683,0), (384,0,0,2), (385,0,0,5), (386,0,0,2), (387,0,0,3), (388,0,0,2), (389,1,151303,0), (390,0,0,2), (391,0,0,17), (392,0,0,2), (393,0,0,3), (394,0,0,2), (395,0,0,5), (396,0,0,2), (397,1,157579,0), (398,0,0,2), (399,0,0,3)]

def table5 : List Entry :=
  [(400,0,0,2), (401,1,160789,0), (402,0,0,2), (403,0,0,13), (404,0,0,2), (405,0,0,3), (406,0,0,2), (407,0,0,11), (408,0,0,2), (409,1,167269,0), (410,0,0,2), (411,0,0,3), (412,0,0,2), (413,0,0,7), (414,0,0,2), (415,0,0,5), (416,0,0,2), (417,0,0,3), (418,0,0,2), (419,1,175543,0), (420,0,0,2), (421,1,177239,0), (422,0,0,2), (423,0,0,3), (424,0,0,2), (425,0,0,5), (426,0,0,2), (427,0,0,7), (428,0,0,2), (429,0,0,3), (430,0,0,2), (431,1,185753,0), (432,0,0,2), (433,1,187477,0), (434,0,0,2), (435,0,0,3), (436,0,0,2), (437,0,0,19), (438,0,0,2), (439,1,192697,0), (440,0,0,2), (441,0,0,3), (442,0,0,2), (443,1,196247,0), (444,0,0,2), (445,0,0,5), (446,0,0,2), (447,0,0,3), (448,0,0,2), (449,1,201599,0), (450,0,0,2), (451,0,0,11), (452,0,0,2), (453,0,0,3), (454,0,0,2), (455,0,0,5), (456,0,0,2), (457,1,208843,0), (458,0,0,2), (459,0,0,3), (460,0,0,2), (461,1,212507,0), (462,0,0,2), (463,1,214363,0), (464,0,0,2), (465,0,0,3), (466,0,0,2), (467,1,218087,0), (468,0,0,2), (469,0,0,7), (470,0,0,2), (471,0,0,3), (472,0,0,2), (473,0,0,11), (474,0,0,2), (475,0,0,5), (476,0,0,2), (477,0,0,3), (478,0,0,2), (479,1,229433,0), (480,0,0,2), (481,0,0,13), (482,0,0,2), (483,0,0,3), (484,0,0,2), (485,0,0,5), (486,0,0,2), (487,1,237163,0), (488,0,0,2), (489,0,0,3), (490,0,0,2), (491,1,241079,0), (492,0,0,2), (493,0,0,17), (494,0,0,2), (495,0,0,3), (496,0,0,2), (497,0,0,7), (498,0,0,2), (499,1,248987,0)]

def table6 : List Entry :=
  [(500,0,0,2), (501,0,0,3), (502,0,0,2), (503,1,253003,0), (504,0,0,2), (505,0,0,5), (506,0,0,2), (507,0,0,3), (508,0,0,2), (509,1,259033,0), (510,0,0,2), (511,0,0,7), (512,0,0,2), (513,0,0,3), (514,0,0,2), (515,0,0,5), (516,0,0,2), (517,0,0,11), (518,0,0,2), (519,0,0,3), (520,0,0,2), (521,1,271429,0), (522,0,0,2), (523,1,273527,0), (524,0,0,2), (525,0,0,3), (526,0,0,2), (527,0,0,17), (528,0,0,2), (529,0,0,23), (530,0,0,2), (531,0,0,3), (532,0,0,2), (533,0,0,13), (534,0,0,2), (535,0,0,5), (536,0,0,2), (537,0,0,3), (538,0,0,2), (539,0,0,7), (540,0,0,2), (541,1,292679,0), (542,0,0,2), (543,0,0,3), (544,0,0,2), (545,0,0,5), (546,0,0,2), (547,1,299197,0), (548,0,0,2), (549,0,0,3), (550,0,0,2), (551,0,0,19), (552,0,0,2), (553,0,0,7), (554,0,0,2), (555,0,0,3), (556,0,0,2), (557,1,310243,0), (558,0,0,2), (559,0,0,13), (560,0,0,2), (561,0,0,3), (562,0,0,2), (563,1,316961,0), (564,0,0,2), (565,0,0,5), (566,0,0,2), (567,0,0,3), (568,0,0,2), (569,1,323759,0), (570,0,0,2), (571,1,326023,0), (572,0,0,2), (573,0,0,3), (574,0,0,2), (575,0,0,5), (576,0,0,2), (577,1,332921,0), (578,0,0,2), (579,0,0,3), (580,0,0,2), (581,0,0,7), (582,0,0,2), (583,0,0,11), (584,0,0,2), (585,0,0,3), (586,0,0,2), (587,1,344567,0), (588,0,0,2), (589,0,0,19), (590,0,0,2), (591,0,0,3), (592,0,0,2), (593,1,351643,0), (594,0,0,2), (595,0,0,5), (596,0,0,2), (597,0,0,3), (598,0,0,2), (599,1,358793,0)]

def table7 : List Entry :=
  [(600,0,0,2), (601,1,361183,0), (602,0,0,2), (603,0,0,3), (604,0,0,2), (605,0,0,5), (606,0,0,2), (607,1,368447,0), (608,0,0,2), (609,0,0,3), (610,0,0,2), (611,0,0,13), (612,0,0,2), (613,1,375761,0), (614,0,0,2), (615,0,0,3), (616,0,0,2), (617,1,380657,0), (618,0,0,2), (619,1,383153,0), (620,0,0,2), (621,0,0,3), (622,0,0,2), (623,0,0,7), (624,0,0,2), (625,0,0,5), (626,0,0,2), (627,0,0,3), (628,0,0,2), (629,0,0,17), (630,0,0,2), (631,1,398149,0), (632,0,0,2), (633,0,0,3), (634,0,0,2), (635,0,0,5), (636,0,0,2), (637,0,0,7), (638,0,0,2), (639,0,0,3), (640,0,0,2), (641,1,410857,0), (642,0,0,2), (643,1,413443,0), (644,0,0,2), (645,0,0,3), (646,0,0,2), (647,1,418603,0), (648,0,0,2), (649,0,0,11), (650,0,0,2), (651,0,0,3), (652,0,0,2), (653,1,426407,0), (654,0,0,2), (655,0,0,5), (656,0,0,2), (657,0,0,3), (658,0,0,2), (659,1,434267,0), (660,0,0,2), (661,1,436913,0), (662,0,0,2), (663,0,0,3), (664,0,0,2), (665,0,0,5), (666,0,0,2), (667,0,0,23), (668,0,0,2), (669,0,0,3), (670,0,0,2), (671,0,0,11), (672,0,0,2), (673,1,452923,0), (674,0,0,2), (675,0,0,3), (676,0,0,2), (677,1,458327,0), (678,0,0,2), (679,0,0,7), (680,0,0,2), (681,0,0,3), (682,0,0,2), (683,1,466483,0), (684,0,0,2), (685,0,0,5), (686,0,0,2), (687,0,0,3), (688,0,0,2), (689,0,0,13), (690,0,0,2), (691,1,477469,0), (692,0,0,2), (693,0,0,3), (694,0,0,2), (695,0,0,5), (696,0,0,2), (697,0,0,17), (698,0,0,2), (699,0,0,3)]

def table8 : List Entry :=
  [(700,0,0,2), (701,1,491377,0), (702,0,0,2), (703,0,0,19), (704,0,0,2), (705,0,0,3), (706,0,0,2), (707,0,0,7), (708,0,0,2), (709,1,502669,0), (710,0,0,2), (711,0,0,3), (712,0,0,2), (713,0,0,23), (714,0,0,2), (715,0,0,5), (716,0,0,2), (717,0,0,3), (718,0,0,2), (719,1,516959,0), (720,0,0,2), (721,0,0,7), (722,0,0,2), (723,0,0,3), (724,0,0,2), (725,0,0,5), (726,0,0,2), (727,1,528527,0), (728,0,0,2), (729,0,0,3), (730,0,0,2), (731,0,0,17), (732,0,0,2), (733,1,537287,0), (734,0,0,2), (735,0,0,3), (736,0,0,2), (737,0,0,11), (738,0,0,2), (739,1,546109,0), (740,0,0,2), (741,0,0,3), (742,0,0,2), (743,1,552047,0), (744,0,0,2), (745,0,0,5), (746,0,0,2), (747,0,0,3), (748,0,0,2), (749,0,0,7), (750,0,0,2), (751,1,563999,0), (752,0,0,2), (753,0,0,3), (754,0,0,2), (755,0,0,5), (756,0,0,2), (757,1,573047,0), (758,0,0,2), (759,0,0,3), (760,0,0,2), (761,1,579119,0), (762,0,0,2), (763,0,0,7), (764,0,0,2), (765,0,0,3), (766,0,0,2), (767,0,0,13), (768,0,0,2), (769,1,591341,0), (770,0,0,2), (771,0,0,3), (772,0,0,2), (773,1,597523,0), (774,0,0,2), (775,0,0,5), (776,0,0,2), (777,0,0,3), (778,0,0,2), (779,0,0,19), (780,0,0,2), (781,0,0,11), (782,0,0,2), (783,0,0,3), (784,0,0,2), (785,0,0,5), (786,0,0,2), (787,1,619363,0), (788,0,0,2), (789,0,0,3), (790,0,0,2), (791,0,0,7), (792,0,0,2), (793,0,0,13), (794,0,0,2), (795,0,0,3), (796,0,0,2), (797,1,635207,0), (798,0,0,2), (799,0,0,17)]

def table9 : List Entry :=
  [(800,0,0,2), (801,0,0,3), (802,0,0,2), (803,0,0,11), (804,0,0,2), (805,0,0,5), (806,0,0,2), (807,0,0,3), (808,0,0,2), (809,1,654439,0), (810,0,0,2), (811,1,657719,0), (812,0,0,2), (813,0,0,3), (814,0,0,2), (815,0,0,5), (816,0,0,2), (817,0,0,19), (818,0,0,2), (819,0,0,3), (820,0,0,2), (821,1,674017,0), (822,0,0,2), (823,1,677323,0), (824,0,0,2), (825,0,0,3), (826,0,0,2), (827,1,683923,0), (828,0,0,2), (829,1,687233,0), (830,0,0,2), (831,0,0,3), (832,0,0,2), (833,0,0,7), (834,0,0,2), (835,0,0,5), (836,0,0,2), (837,0,0,3), (838,0,0,2), (839,1,703907,0), (840,0,0,2), (841,0,0,29), (842,0,0,2), (843,0,0,3), (844,0,0,2), (845,0,0,5), (846,0,0,2), (847,0,0,7), (848,0,0,2), (849,0,0,3), (850,0,0,2), (851,0,0,23), (852,0,0,2), (853,1,727589,0), (854,0,0,2), (855,0,0,3), (856,0,0,2), (857,1,734443,0), (858,0,0,2), (859,1,737873,0), (860,0,0,2), (861,0,0,3), (862,0,0,2), (863,1,744767,0), (864,0,0,2), (865,0,0,5), (866,0,0,2), (867,0,0,3), (868,0,0,2), (869,0,0,11), (870,0,0,2), (871,0,0,13), (872,0,0,2), (873,0,0,3), (874,0,0,2), (875,0,0,5), (876,0,0,2), (877,1,769123,0), (878,0,0,2), (879,0,0,3), (880,0,0,2), (881,1,776159,0), (882,0,0,2), (883,1,779663,0), (884,0,0,2), (885,0,0,3), (886,0,0,2), (887,1,786763,0), (888,0,0,2), (889,0,0,7), (890,0,0,2), (891,0,0,3), (892,0,0,2), (893,0,0,19), (894,0,0,2), (895,0,0,5), (896,0,0,2), (897,0,0,3), (898,0,0,2), (899,0,0,29)]

def table10 : List Entry :=
  [(900,0,0,2), (901,0,0,17), (902,0,0,2), (903,0,0,3), (904,0,0,2), (905,0,0,5), (906,0,0,2), (907,1,822631,0), (908,0,0,2), (909,0,0,3), (910,0,0,2), (911,1,829883,0), (912,0,0,2), (913,0,0,11), (914,0,0,2), (915,0,0,3), (916,0,0,2), (917,0,0,7), (918,0,0,2), (919,1,844553,0), (920,0,0,2), (921,0,0,3), (922,0,0,2), (923,0,0,13), (924,0,0,2), (925,0,0,5), (926,0,0,2), (927,0,0,3), (928,0,0,2), (929,1,863017,0), (930,0,0,2), (931,0,0,7), (932,0,0,2), (933,0,0,3), (934,0,0,2), (935,0,0,5), (936,0,0,2), (937,1,877949,0), (938,0,0,2), (939,0,0,3), (940,0,0,2), (941,1,885473,0), (942,0,0,2), (943,0,0,23), (944,0,0,2), (945,0,0,3), (946,0,0,2), (947,1,896803,0), (948,0,0,2), (949,0,0,13), (950,0,0,2), (951,0,0,3), (952,0,0,2), (953,1,908197,0), (954,0,0,2), (955,0,0,5), (956,0,0,2), (957,0,0,3), (958,0,0,2), (959,0,0,7), (960,0,0,2), (961,0,0,31), (962,0,0,2), (963,0,0,3), (964,0,0,2), (965,0,0,5), (966,0,0,2), (967,1,935071,0), (968,0,0,2), (969,0,0,3), (970,0,0,2), (971,1,942827,0), (972,0,0,2), (973,0,0,7), (974,0,0,2), (975,0,0,3), (976,0,0,2), (977,1,954517,0), (978,0,0,2), (979,0,0,11), (980,0,0,2), (981,0,0,3), (982,0,0,2), (983,1,966271,0), (984,0,0,2), (985,0,0,5), (986,0,0,2), (987,0,0,3), (988,0,0,2), (989,0,0,23), (990,0,0,2), (991,1,982067,0), (992,0,0,2), (993,0,0,3), (994,0,0,2), (995,0,0,5), (996,0,0,2), (997,1,993997,0), (998,0,0,2), (999,0,0,3)]

def table11 : List Entry :=
  [(1000,0,0,2)]

set_option maxRecDepth 1000000 in
theorem table1_check : allEntries table1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table2_check : allEntries table2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table3_check : allEntries table3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table4_check : allEntries table4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table5_check : allEntries table5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table6_check : allEntries table6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table7_check : allEntries table7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table8_check : allEntries table8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table9_check : allEntries table9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table10_check : allEntries table10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table11_check : allEntries table11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table1_cov : table1.map Prod.fst = List.range' 0 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table2_cov : table2.map Prod.fst = List.range' 100 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table3_cov : table3.map Prod.fst = List.range' 200 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table4_cov : table4.map Prod.fst = List.range' 300 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table5_cov : table5.map Prod.fst = List.range' 400 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table6_cov : table6.map Prod.fst = List.range' 500 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table7_cov : table7.map Prod.fst = List.range' 600 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table8_cov : table8.map Prod.fst = List.range' 700 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table9_cov : table9.map Prod.fst = List.range' 800 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table10_cov : table10.map Prod.fst = List.range' 900 100 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table11_cov : table11.map Prod.fst = List.range' 1000 1 := by decide +kernel

theorem mem_of_cov {l : List Entry} {a b n : ℕ}
    (hcov : l.map Prod.fst = List.range' a b)
    (hn : n ∈ List.range' a b) :
    ∃ e ∈ l, e.1 = n := by
  have : n ∈ l.map Prod.fst := hcov ▸ hn
  rcases List.mem_map.mp this with ⟨e, he, rfl⟩
  exact ⟨e, he, rfl⟩


theorem totient_sq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).totient = p * (p - 1) := by
  have h := Nat.totient_prime_pow hp (n := 2) (by norm_num)
  simpa using h

theorem conclusion_of_entry {p : ℕ} (hp : p.Prime) (hp1000 : p ≤ 1000)
    {e : Entry} (hep : e.1 = p) (hok : entryOk e = true) :
    ∃ q : ℕ, q.Prime ∧ (p ^ 2).totient < q ∧ q < p ^ 2 := by
  obtain ⟨a, tag, q, d⟩ := e
  simp only at hep
  cases hep
  have hp2 := hp.two_le
  rw [entryOk] at hok
  rw [if_neg (by omega : ¬ p < 2)] at hok
  by_cases htag : tag = 0
  · rw [if_pos htag] at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hd1 := hok.1.1
    have hdp := hok.1.2
    have hdmod := hok.2
    have hdvd := Nat.dvd_of_mod_eq_zero hdmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
  · rw [if_neg htag] at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hqbool := hok.1.1.2
    have hlow := hok.1.2
    have hhigh := hok.2
    refine ⟨q, prime_of_isPrimeBool (by nlinarith) hqbool, ?_, by nlinarith⟩
    rw [totient_sq hp]
    exact hlow

set_option maxHeartbeats 1000000 in
theorem finite_range {p : ℕ} (hp : p.Prime) (hp1000 : p ≤ 1000) :
    ∃ q : ℕ, q.Prime ∧ (p ^ 2).totient < q ∧ q < p ^ 2 := by
  have dispatch : ∀ l : List Entry, ∀ a b : ℕ,
      allEntries l = true →
      l.map Prod.fst = List.range' a b →
      p ∈ List.range' a b →
      ∃ q : ℕ, q.Prime ∧ (p ^ 2).totient < q ∧ q < p ^ 2 := by
    intro l a b hl hcov hmem
    rcases mem_of_cov hcov hmem with ⟨e, he, hep⟩
    exact conclusion_of_entry hp hp1000 hep (entryOk_of_mem hl he)
  have hdiv : p / 100 ≤ 10 := by
    apply Nat.div_le_of_le_mul; omega
  interval_cases h : p / 100 <;>
    first
      | exact dispatch table1 0 100 table1_check table1_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table2 100 100 table2_check table2_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table3 200 100 table3_check table3_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table4 300 100 table4_check table4_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table5 400 100 table5_check table5_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table6 500 100 table6_check table6_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table7 600 100 table7_check table7_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table8 700 100 table8_check table8_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table9 800 100 table9_check table9_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table10 900 100 table10_check table10_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)
      | exact dispatch table11 1000 1 table11_check table11_cov (List.mem_range'.mpr ⟨p - 100 * (p / 100), by omega, by omega⟩)

theorem criterion_one {p : ℕ} (hp : p.Prime)
    (hq : (p ^ 2 - 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ (p ^ 2).totient < q ∧ q < p ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  refine ⟨(k + 2) ^ 2 - 1, hq, ?_, ?_⟩
  · rw [totient_sq hp]
    have e1 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
    have e2 : (k + 2) * (k + 2 - 1) = k * k + 3 * k + 2 := by
      have : k + 2 - 1 = k + 1 := by omega
      rw [this]; ring
    omega
  · have e1 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
    omega

theorem criterion_two {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : (p ^ 2 - 2).Prime) :
    ∃ q : ℕ, q.Prime ∧ (p ^ 2).totient < q ∧ q < p ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  refine ⟨(k + 3) ^ 2 - 2, hq, ?_, ?_⟩
  · rw [totient_sq hp]
    have e1 : (k + 3) ^ 2 = k * k + 6 * k + 9 := by ring
    have e2 : (k + 3) * (k + 3 - 1) = k * k + 5 * k + 6 := by
      have : k + 3 - 1 = k + 2 := by omega
      rw [this]; ring
    omega
  · have e1 : (k + 3) ^ 2 = k * k + 6 * k + 9 := by ring
    omega

theorem necessary_of_witness {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hlow : (p ^ 2).totient < q)
    (hhigh : q < p ^ 2) :
    p < q ∧ q % p ≠ 0 ∧ (p = 2 ∨ Odd q) := by
  have hp2 := hp.two_le
  rw [totient_sq hp] at hlow
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have e2 : (k + 2) * (k + 2 - 1) = k * k + 3 * k + 2 := by
    have : k + 2 - 1 = k + 1 := by omega
    rw [this]; ring
  rw [e2] at hlow
  refine ⟨by nlinarith [Nat.zero_le (k * k)], ?_, ?_⟩
  · intro hmod
    have hdvd : (k + 2) ∣ q := Nat.dvd_of_mod_eq_zero hmod
    have hqeq := (Nat.Prime.dvd_iff_eq hq (by omega)).mp hdvd
    omega
  · by_cases hk : k = 0
    · exact Or.inl (by omega)
    · right
      have hq2 : q ≠ 2 := by
        rintro rfl
        nlinarith [Nat.zero_le (k * k)]
      exact Nat.Prime.odd_of_ne_two hq hq2

theorem h1_subcase {p : ℕ} (hp : p.Prime) (hp1000 : p ≤ 1000) :
    ∃ q : ℕ, q.Prime ∧ (p ^ 2).totient < q ∧ q < p ^ 2 :=
  finite_range hp hp1000

#print axioms finite_range
#print axioms criterion_one
#print axioms criterion_two
#print axioms necessary_of_witness
#print axioms h1_subcase
#print axioms table1_check
#print axioms table1_cov

end Erdos49Sub
