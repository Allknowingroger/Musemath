import Mathlib.Tactic

/-!
# Brocard.brocard_conjecture.R1.H1 — subcases (explicitly non-progress)

Stated step H1: for every `x ≥ 2` there is a prime
`p` with `x^2 < p < x*(x+1)` (Brocard-type prime
gap).  Bounded audit found no elementary full
proof.  Honestly non-progress subcases, chosen
under an easy-problem steer (modest scope, fast
compile):

* the conclusion for every `2 ≤ x ≤ 500`, by a
  499-entry witness table `(x, p)` in two chunks
  of at most 250, kernel-checked validity and
  coverage; primality by an own trial-division
  test (divisors `2..501`, soundness proved);
* criteria: `x^2+1` prime, or `x*(x+1)-1` prime,
  each give the conclusion;
* necessary conditions on any witness: `p` odd
  and `x < p`.

`x > 500` outside the criteria and the full H1
are untouched.  Explicitly non-progress.
Standard definitions only (`Nat.Prime`).
Trial-division machinery adapted from my own
earlier entries.
No `sorry`/`native_decide` (words in comment only).
-/

namespace BrocardH1

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 500)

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

theorem pairwise_range'_le (s : ℕ) : ∀ n : ℕ,
    (List.range' s n).Pairwise (· ≤ ·) := by
  intro n
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    constructor
    · intro b hb
      rw [List.mem_range'] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      omega
    · exact ih (s := s + 1)

set_option maxRecDepth 1000000 in
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 251000)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 501 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 500 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 500).Pairwise (· ≤ ·) :=
    pairwise_range'_le 2 500
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

abbrev Entry := ℕ × ℕ

def entryOk (e : Entry) : Bool :=
  decide (e.1 ^ 2 < e.2 ∧ e.2 < e.1 * (e.1 + 1)
    ∧ e.2 ≤ 251000) && isPrimeBool e.2

theorem conclusion_of_entryOk {e : Entry}
    (h : entryOk e = true) :
    ∃ p : ℕ, p.Prime ∧ e.1 ^ 2 < p ∧ p < e.1 * (e.1 + 1) := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨e.2, prime_of_isPrimeBool h.1.2.2 h.2, h.1.1, h.1.2.1⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def table1 : List Entry := [(2, 5), (3, 11), (4, 17), (5, 29), (6, 37), (7, 53), (8, 67), (9, 83), (10, 101), (11, 127), (12, 149), (13, 173), (14, 197), (15, 227), (16, 257), (17, 293), (18, 331), (19, 367), (20, 401), (21, 443), (22, 487), (23, 541), (24, 577), (25, 631), (26, 677), (27, 733), (28, 787), (29, 853), (30, 907), (31, 967), (32, 1031), (33, 1091), (34, 1163), (35, 1229), (36, 1297), (37, 1373), (38, 1447), (39, 1523), (40, 1601), (41, 1693), (42, 1777), (43, 1861), (44, 1949), (45, 2027), (46, 2129), (47, 2213), (48, 2309), (49, 2411), (50, 2503), (51, 2609), (52, 2707), (53, 2819), (54, 2917), (55, 3037), (56, 3137), (57, 3251), (58, 3371), (59, 3491), (60, 3607), (61, 3727), (62, 3847), (63, 3989), (64, 4099), (65, 4229), (66, 4357), (67, 4493), (68, 4637), (69, 4783), (70, 4903), (71, 5051), (72, 5189), (73, 5333), (74, 5477), (75, 5639), (76, 5779), (77, 5939), (78, 6089), (79, 6247), (80, 6421), (81, 6563), (82, 6733), (83, 6899), (84, 7057), (85, 7229), (86, 7411), (87, 7573), (88, 7753), (89, 7927), (90, 8101), (91, 8287), (92, 8467), (93, 8663), (94, 8837), (95, 9029), (96, 9221), (97, 9413), (98, 9613), (99, 9803), (100, 10007), (101, 10211), (102, 10427), (103, 10613), (104, 10831), (105, 11027), (106, 11239), (107, 11467), (108, 11677), (109, 11887), (110, 12101), (111, 12323), (112, 12547), (113, 12781), (114, 13001), (115, 13229), (116, 13457), (117, 13691), (118, 13931), (119, 14173), (120, 14401), (121, 14653), (122, 14887), (123, 15131), (124, 15377), (125, 15629), (126, 15877), (127, 16139), (128, 16411), (129, 16649), (130, 16901), (131, 17167), (132, 17431), (133, 17707), (134, 17957), (135, 18229), (136, 18503), (137, 18773), (138, 19051), (139, 19333), (140, 19603), (141, 19889), (142, 20173), (143, 20477), (144, 20743), (145, 21031), (146, 21317), (147, 21611), (148, 21911), (149, 22229), (150, 22501), (151, 22807), (152, 23117), (153, 23417), (154, 23719), (155, 24029), (156, 24337), (157, 24659), (158, 24967), (159, 25301), (160, 25601), (161, 25931), (162, 26249), (163, 26573), (164, 26903), (165, 27239), (166, 27581), (167, 27893), (168, 28229), (169, 28571), (170, 28901), (171, 29243), (172, 29587), (173, 29947), (174, 30293), (175, 30631), (176, 30977), (177, 31333), (178, 31687), (179, 32051), (180, 32401), (181, 32771), (182, 33149), (183, 33493), (184, 33857), (185, 34231), (186, 34603), (187, 34981), (188, 35353), (189, 35729), (190, 36107), (191, 36493), (192, 36871), (193, 37253), (194, 37643), (195, 38039), (196, 38431), (197, 38821), (198, 39209), (199, 39607), (200, 40009), (201, 40423), (202, 40813), (203, 41213), (204, 41617), (205, 42043), (206, 42437), (207, 42853), (208, 43271), (209, 43691), (210, 44101), (211, 44531), (212, 44953), (213, 45377), (214, 45817), (215, 46229), (216, 46663), (217, 47093), (218, 47527), (219, 47963), (220, 48407), (221, 48847), (222, 49297), (223, 49739), (224, 50177), (225, 50627), (226, 51109), (227, 51539), (228, 51991), (229, 52453), (230, 52901), (231, 53377), (232, 53831), (233, 54293), (234, 54767), (235, 55229), (236, 55697), (237, 56171), (238, 56659), (239, 57131), (240, 57601), (241, 58099), (242, 58567), (243, 59051), (244, 59539), (245, 60029), (246, 60521), (247, 61027), (248, 61507), (249, 62003), (250, 62501), (251, 63029)]

set_option maxRecDepth 1000000 in
theorem table1_check : table1.all entryOk = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov : (List.range' 2 250).all (fun x => table1.any (fun e => e.1 == x)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def table2 : List Entry := [(252, 63521), (253, 64013), (254, 64553), (255, 65027), (256, 65537), (257, 66067), (258, 66569), (259, 67103), (260, 67601), (261, 68141), (262, 68659), (263, 69191), (264, 69697), (265, 70229), (266, 70769), (267, 71293), (268, 71837), (269, 72367), (270, 72901), (271, 73453), (272, 73999), (273, 74531), (274, 75079), (275, 75629), (276, 76207), (277, 76733), (278, 77291), (279, 77849), (280, 78401), (281, 78977), (282, 79531), (283, 80107), (284, 80657), (285, 81233), (286, 81799), (287, 82373), (288, 82963), (289, 83537), (290, 84121), (291, 84691), (292, 85297), (293, 85853), (294, 86441), (295, 87037), (296, 87623), (297, 88211), (298, 88807), (299, 89413), (300, 90001), (301, 90617), (302, 91229), (303, 91811), (304, 92419), (305, 93047), (306, 93637), (307, 94253), (308, 94873), (309, 95483), (310, 96137), (311, 96731), (312, 97367), (313, 97973), (314, 98597), (315, 99233), (316, 99859), (317, 100493), (318, 101141), (319, 101771), (320, 102407), (321, 103043), (322, 103687), (323, 104347), (324, 104987), (325, 105649), (326, 106277), (327, 106937), (328, 107599), (329, 108247), (330, 108907), (331, 109567), (332, 110233), (333, 110899), (334, 111577), (335, 112237), (336, 112901), (337, 113591), (338, 114259), (339, 114941), (340, 115601), (341, 116293), (342, 116969), (343, 117659), (344, 118343), (345, 119027), (346, 119723), (347, 120413), (348, 121123), (349, 121843), (350, 122501), (351, 123203), (352, 123911), (353, 124633), (354, 125329), (355, 126031), (356, 126739), (357, 127453), (358, 128173), (359, 128903), (360, 129607), (361, 130337), (362, 131059), (363, 131771), (364, 132499), (365, 133241), (366, 133963), (367, 134699), (368, 135427), (369, 136163), (370, 136943), (371, 137653), (372, 138389), (373, 139133), (374, 139883), (375, 140627), (376, 141397), (377, 142151), (378, 142897), (379, 143651), (380, 144407), (381, 145177), (382, 145931), (383, 146701), (384, 147457), (385, 148229), (386, 148997), (387, 149771), (388, 150551), (389, 151337), (390, 152111), (391, 152897), (392, 153689), (393, 154459), (394, 155251), (395, 156041), (396, 156817), (397, 157627), (398, 158407), (399, 159209), (400, 160001), (401, 160807), (402, 161611), (403, 162413), (404, 163223), (405, 164039), (406, 164837), (407, 165653), (408, 166471), (409, 167309), (410, 168109), (411, 168937), (412, 169751), (413, 170579), (414, 171401), (415, 172243), (416, 173059), (417, 173891), (418, 174737), (419, 175573), (420, 176401), (421, 177257), (422, 178091), (423, 178931), (424, 179779), (425, 180629), (426, 181499), (427, 182333), (428, 183191), (429, 184043), (430, 184901), (431, 185767), (432, 186629), (433, 187507), (434, 188359), (435, 189229), (436, 190097), (437, 190979), (438, 191861), (439, 192737), (440, 193601), (441, 194483), (442, 195389), (443, 196271), (444, 197137), (445, 198031), (446, 198929), (447, 199811), (448, 200713), (449, 201611), (450, 202519), (451, 203417), (452, 204311), (453, 205211), (454, 206123), (455, 207029), (456, 207941), (457, 208877), (458, 209767), (459, 210709), (460, 211619), (461, 212557), (462, 213449), (463, 214373), (464, 215297), (465, 216233), (466, 217157), (467, 218107), (468, 219031), (469, 219971), (470, 220901), (471, 221849), (472, 222787), (473, 223747), (474, 224677), (475, 225629), (476, 226601), (477, 227531), (478, 228509), (479, 229459), (480, 230431), (481, 231367), (482, 232333), (483, 233293), (484, 234259), (485, 235231), (486, 236207), (487, 237173), (488, 238151), (489, 239137), (490, 240101), (491, 241093), (492, 242069), (493, 243073), (494, 244043), (495, 245029), (496, 246017), (497, 247031), (498, 248021), (499, 249017), (500, 250007)]

set_option maxRecDepth 1000000 in
theorem table2_check : table2.all entryOk = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_cov : (List.range' 252 249).all (fun x => table2.any (fun e => e.1 == x)) = true := by decide +kernel

theorem finite_range {x : ℕ} (hx : 2 ≤ x) (hx2 : x ≤ 500) :
    ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1) := by
  have hcov : ∀ (l : List Entry) (lo len : ℕ),
      (List.range' lo len).all (fun x => l.any (fun e => e.1 == x)) = true →
      x ∈ List.range' lo len → ∃ e ∈ l, e.1 = x := by
    intro l lo len hall hmem
    rw [List.all_eq_true] at hall
    have := hall x hmem
    rw [List.any_eq_true] at this
    obtain ⟨e, he, hbeq⟩ := this
    exact ⟨e, he, by simpa using hbeq⟩
  have hmem : ∀ lo len : ℕ, lo ≤ x → x < lo + len →
      x ∈ List.range' lo len := by
    intro lo len h1 h2
    exact List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩
  have finish : ∀ l : List Entry, l.all entryOk = true →
      (∃ e ∈ l, e.1 = x) →
      ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1) := by
    intro l hall ⟨e, he, heq⟩
    rw [List.all_eq_true] at hall
    have hc := conclusion_of_entryOk (hall e he)
    rwa [heq] at hc
  by_cases h : x ≤ 251
  · exact finish table1 table1_check
      (hcov table1 2 250 table1_cov (hmem 2 250 hx (by omega)))
  · exact finish table2 table2_check
      (hcov table2 252 249 table2_cov (hmem 252 249 (by omega) (by omega)))

theorem criterion_succ {x : ℕ} (hx : 2 ≤ x)
    (h : (x ^ 2 + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1) :=
  ⟨x ^ 2 + 1, h, by omega, by nlinarith⟩

theorem criterion_pred {x : ℕ} (hx : 2 ≤ x)
    (h : (x * (x + 1) - 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1) :=
  ⟨x * (x + 1) - 1, h, by
    have heq : x * (x + 1) = x ^ 2 + x := by ring
    omega, by
    have : 0 < x * (x + 1) := by positivity
    omega⟩

theorem necessary_of_witness {x p : ℕ} (hx : 2 ≤ x)
    (hp : p.Prime) (h1 : x ^ 2 < p) (h2 : p < x * (x + 1)) :
    Odd p ∧ x < p := by
  constructor
  · rcases hp.eq_two_or_odd with rfl | hodd
    · nlinarith
    · exact Nat.odd_iff.mpr hodd
  · nlinarith

theorem H1_subcase {x : ℕ} (hx : 2 ≤ x)
    (h : x ≤ 500 ∨ (x ^ 2 + 1).Prime
      ∨ (x * (x + 1) - 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1) := by
  rcases h with h | h | h
  · exact finite_range hx h
  · exact criterion_succ hx h
  · exact criterion_pred hx h

#print axioms finite_range
#print axioms criterion_succ
#print axioms criterion_pred
#print axioms necessary_of_witness
#print axioms H1_subcase
#print axioms table1_check
#print axioms table1_cov

end BrocardH1
