import Mathlib.Tactic

/-!
# oeis-a387760.R1.H1 — full proof

Stated step H1: for `k ≤ 256`,
`(64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime`
if and only if `k ∈ ({1, 7} : Set ℕ)`.

This file proves H1 in full.  At `k = 1` the two numbers are
`191` and `193`; at `k = 7` they are `139967` and `139969`,
all prime by `norm_num`.  For every other `k ≤ 256` a
certificate table gives a proper divisor `d`
(`1 < d < 64 * 3 ^ k`) of one of the two numbers, so that
number is not prime.  The table is checked in the kernel
(`decide`) in five chunks, together with coverage of all
`k` in `0 .. 256` except `1` and `7`.
-/

namespace A387760H1

/-- Boolean checker for one certificate entry `(k, isPlus, d)`:
`d` is a proper divisor of `64 * 3 ^ k + 1` if `isPlus`,
else of `64 * 3 ^ k - 1`. -/
def checkEntry (e : ℕ × Bool × ℕ) : Bool :=
  decide (1 < e.2.2) && decide (e.2.2 + 1 < 64 * 3 ^ e.1) &&
    ((64 * 3 ^ e.1 + (if e.2.1 then 1 else 0) -
      (if e.2.1 then 0 else 1)) % e.2.2 == 0)

/-- A checked entry rules out both numbers being prime. -/
theorem not_both_prime_of_mem {k : ℕ}
    {table : List (ℕ × Bool × ℕ)}
    (hcheck : table.all checkEntry = true)
    (hmem : k ∈ table.map Prod.fst) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hcheck e he
  unfold checkEntry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hd1, hdlt⟩, hmod⟩ := h
  intro hboth
  by_cases hplus : e.2.1
  · have hdvd : e.2.2 ∣ 64 * 3 ^ e.1 + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      simpa [hplus] using hmod
    have h1 := (Nat.prime_def_lt.mp hboth.2).2 e.2.2 (by omega) hdvd
    omega
  · have hdvd : e.2.2 ∣ 64 * 3 ^ e.1 - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      simpa [hplus] using hmod
    have h1 := (Nat.prime_def_lt.mp hboth.1).2 e.2.2 (by omega) hdvd
    omega

-- Certificate table chunk 1: k = 0 .. 52 (excluding 1, 7 where present).
set_option maxRecDepth 1000000 in
def table1 : List (ℕ × Bool × ℕ) :=
  [    (0, false, 3), (2, false, 5), (3, true, 7),
    (4, true, 5), (5, true, 103), (6, false, 5),
    (8, true, 5), (9, true, 7), (10, false, 5),
    (11, false, 839), (12, true, 5), (13, false, 11),
    (14, false, 5), (15, true, 7), (16, true, 5),
    (17, false, 83), (18, false, 5), (19, false, 61),
    (20, true, 5), (21, true, 7), (22, false, 5),
    (23, false, 11), (24, true, 5), (25, false, 193),
    (26, false, 5), (27, true, 7), (28, true, 5),
    (29, false, 61), (30, false, 5), (31, false, 167),
    (32, true, 5), (33, true, 7), (34, false, 5),
    (35, false, 23), (36, true, 5), (37, false, 59),
    (38, false, 5), (39, true, 7), (40, true, 5),
    (41, false, 193), (42, false, 5), (43, false, 11),
    (44, true, 5), (45, true, 7), (46, false, 5),
    (47, true, 1117), (48, true, 5), (49, false, 61),
    (50, false, 5), (51, true, 7), (52, true, 5)]

set_option maxRecDepth 1000000 in
theorem table1_check : table1.all checkEntry = true := by decide
-- Certificate table chunk 2: k = 53 .. 103 (excluding 1, 7 where present).
set_option maxRecDepth 1000000 in
def table2 : List (ℕ × Bool × ℕ) :=
  [    (53, false, 11), (54, false, 5), (55, true, 151),
    (56, true, 5), (57, true, 7), (58, false, 5),
    (59, false, 47), (60, true, 5), (61, false, 7177),
    (62, false, 5), (63, true, 7), (64, true, 5),
    (65, true, 67), (66, false, 5), (67, true, 991),
    (68, true, 5), (69, true, 7), (70, false, 5),
    (71, false, 419), (72, true, 5), (73, false, 11),
    (74, false, 5), (75, true, 7), (76, true, 5),
    (77, true, 1321), (78, false, 5), (79, false, 23),
    (80, true, 5), (81, true, 7), (82, false, 5),
    (83, false, 11), (84, true, 5), (85, true, 727),
    (86, false, 5), (87, true, 7), (88, true, 5),
    (89, false, 61), (90, false, 5), (91, true, 245149),
    (92, true, 5), (93, true, 7), (94, false, 5),
    (95, false, 59), (96, true, 5), (97, true, 193),
    (98, false, 5), (99, true, 7), (100, true, 5),
    (101, false, 23), (102, false, 5), (103, false, 11)]

set_option maxRecDepth 1000000 in
theorem table2_check : table2.all checkEntry = true := by decide
-- Certificate table chunk 3: k = 104 .. 154 (excluding 1, 7 where present).
set_option maxRecDepth 1000000 in
def table3 : List (ℕ × Bool × ℕ) :=
  [    (104, true, 5), (105, true, 7), (106, false, 5),
    (107, true, 103), (108, true, 5), (109, false, 61),
    (110, false, 5), (111, true, 7), (112, true, 5),
    (113, false, 11), (114, false, 5), (115, false, 107),
    (116, true, 5), (117, true, 7), (118, false, 5),
    (119, false, 61), (120, true, 5), (121, false, 193),
    (122, false, 5), (123, true, 7), (124, true, 5),
    (125, true, 3373), (126, false, 5), (127, false, 1451),
    (128, true, 5), (129, true, 7), (130, false, 5),
    (131, true, 67), (132, true, 5), (133, false, 11),
    (134, false, 5), (135, true, 7), (136, true, 5),
    (137, false, 193), (138, false, 5), (139, false, 61),
    (140, true, 5), (141, true, 7), (142, false, 5),
    (143, false, 11), (144, true, 5), (145, false, 23),
    (146, false, 5), (147, true, 7), (148, true, 5),
    (149, false, 61), (150, false, 5), (151, false, 47),
    (152, true, 5), (153, true, 7), (154, false, 5)]

set_option maxRecDepth 1000000 in
theorem table3_check : table3.all checkEntry = true := by decide
-- Certificate table chunk 4: k = 155 .. 205 (excluding 1, 7 where present).
set_option maxRecDepth 1000000 in
def table4 : List (ℕ × Bool × ℕ) :=
  [    (155, true, 151), (156, true, 5), (157, false, 131),
    (158, false, 5), (159, true, 7), (160, true, 5),
    (161, true, 193), (162, false, 5), (163, false, 11),
    (164, true, 5), (165, true, 7), (166, false, 5),
    (167, false, 23), (168, true, 5), (169, false, 61),
    (170, false, 5), (171, true, 7), (172, true, 5),
    (173, false, 11), (174, false, 5), (175, true, 67),
    (176, true, 5), (177, true, 7), (178, false, 5),
    (179, false, 61), (180, true, 5), (181, false, 83),
    (182, false, 5), (183, true, 7), (184, true, 5),
    (185, false, 193), (186, false, 5), (187, true, 1321),
    (188, true, 5), (189, true, 7), (190, false, 5),
    (191, false, 191), (192, true, 5), (193, false, 11),
    (194, false, 5), (195, true, 7), (196, true, 5),
    (197, false, 47), (198, false, 5), (199, false, 61),
    (200, true, 5), (201, true, 7), (202, false, 5),
    (203, false, 11), (204, true, 5), (205, true, 151)]

set_option maxRecDepth 1000000 in
theorem table4_check : table4.all checkEntry = true := by decide
-- Certificate table chunk 5: k = 206 .. 256 (excluding 1, 7 where present).
set_option maxRecDepth 1000000 in
def table5 : List (ℕ × Bool × ℕ) :=
  [    (206, false, 5), (207, true, 7), (208, true, 5),
    (209, false, 61), (210, false, 5), (211, false, 23),
    (212, true, 5), (213, true, 7), (214, false, 5),
    (215, false, 5471), (216, true, 5), (217, false, 193),
    (218, false, 5), (219, true, 7), (220, true, 5),
    (221, false, 107), (222, false, 5), (223, false, 11),
    (224, true, 5), (225, true, 7), (226, false, 5),
    (227, true, 45001267), (228, true, 5), (229, false, 61),
    (230, false, 5), (231, true, 7), (232, true, 5),
    (233, false, 11), (234, false, 5), (235, false, 10079),
    (236, true, 5), (237, true, 7), (238, false, 5),
    (239, false, 61), (240, true, 5), (241, true, 67),
    (242, false, 5), (243, true, 7), (244, true, 5),
    (245, true, 752083), (246, false, 5), (247, true, 13477),
    (248, true, 5), (249, true, 7), (250, false, 5),
    (251, false, 18119), (252, true, 5), (253, false, 11),
    (254, false, 5), (255, true, 7), (256, true, 5)]

set_option maxRecDepth 1000000 in
theorem table5_check : table5.all checkEntry = true := by decide

set_option maxRecDepth 1000000 in
theorem tables_cov :
    (table1 ++ table2 ++ table3 ++ table4 ++ table5).map Prod.fst =
      (List.range 257).filter (fun k => k != 1 && k != 7) := by
  decide

/-- Full H1: for `k ≤ 256`, both `64 * 3 ^ k - 1` and
`64 * 3 ^ k + 1` are prime if and only if `k ∈ {1, 7}`. -/
theorem h1 (k : ℕ) (hk : k ≤ 256) :
    ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) ↔
      k ∈ ({1, 7} : Set ℕ) := by
  constructor
  · intro hboth
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
    push Not at hnot
    have hmem : k ∈ (table1 ++ table2 ++ table3 ++ table4 ++
        table5).map Prod.fst := by
      rw [tables_cov]
      simp [List.mem_filter, List.mem_range]
      omega
    have hcheck : (table1 ++ table2 ++ table3 ++ table4 ++
        table5).all checkEntry = true := by
      simp [List.all_append, table1_check, table2_check,
        table3_check, table4_check, table5_check]
    exact not_both_prime_of_mem hcheck hmem hboth
  · intro hk17
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk17
    rcases hk17 with rfl | rfl <;> norm_num

#print axioms h1
#print axioms tables_cov
#print axioms table1_check

end A387760H1
