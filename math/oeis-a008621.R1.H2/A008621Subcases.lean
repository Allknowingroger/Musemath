import Mathlib.Tactic

/-!
# oeis-a008621.R1.H2 — subcases (explicitly non-progress)

Stated step H2: for `300 < n`, there is a prime
strictly between `n * (n - 1)` and `n ^ 2`, and a
prime strictly between `n ^ 2` and `n * (n + 1)`.
Bounded audit found no elementary full proof
(prime-gap strength).  Chosen under an
easy-problem steer.  This file proves honestly
non-progress subcases:

* the conclusion for every `300 < n ≤ 500`, by a
  200-entry witness table `(n, p, q)` over
  `n = 301..500` in eight chunks of at most 25,
  kernel-checked validity and coverage; primality
  by an own trial-division test (divisors
  `2..501`, soundness proved);
* criteria: `n ^ 2 - 1` and `n ^ 2 + 1` prime, or
  `n ^ 2 - 2` and `n ^ 2 + 2` prime (for `3 ≤ n`);
* necessary conditions on any witness pair:
  both primes are odd and differ by at least `2`.

`n > 500` outside the criteria and the full H2
are untouched.  This is explicitly non-progress.
Definitions are standard (`Nat.Prime`).
Trial-division machinery adapted from my own
earlier entry oeis-a257230.R1.H1.
No `sorry`/`native_decide` (words in this comment
only).  Raised `maxHeartbeats`/`maxRecDepth`
and `decide +kernel` are disclosed below.
-/

namespace OeisA008621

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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 251001)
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
  have hsorted : (List.range' 2 500).Pairwise (· ≤ ·) := by decide
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

def valid (e : ℕ × ℕ × ℕ) : Bool :=
  isPrimeBool e.2.1 && isPrimeBool e.2.2 &&
    decide (e.1 * (e.1 - 1) < e.2.1 ∧ e.2.1 < e.1 ^ 2 ∧
      e.1 ^ 2 < e.2.2 ∧ e.2.2 < e.1 * (e.1 + 1))


def table1 : List (ℕ × ℕ × ℕ) :=
  [(301, 90313, 90617),
  (302, 90907, 91229),
  (303, 91513, 91811),
  (304, 92119, 92419),
  (305, 92723, 93047),
  (306, 93337, 93637),
  (307, 93949, 94253),
  (308, 94559, 94873),
  (309, 95177, 95483),
  (310, 95791, 96137),
  (311, 96419, 96731),
  (312, 97039, 97367),
  (313, 97673, 97973),
  (314, 98297, 98597),
  (315, 98911, 99233),
  (316, 99551, 99859),
  (317, 100183, 100493),
  (318, 100811, 101141),
  (319, 101449, 101771),
  (320, 102101, 102407),
  (321, 102761, 103043),
  (322, 103387, 103687),
  (323, 104009, 104347),
  (324, 104659, 104987),
  (325, 105319, 105649)]

def table2 : List (ℕ × ℕ × ℕ) :=
  [(326, 105953, 106277),
  (327, 106619, 106937),
  (328, 107269, 107599),
  (329, 107923, 108247),
  (330, 108571, 108907),
  (331, 109253, 109567),
  (332, 109897, 110233),
  (333, 110557, 110899),
  (334, 111227, 111577),
  (335, 111893, 112237),
  (336, 112571, 112901),
  (337, 113233, 113591),
  (338, 113909, 114259),
  (339, 114593, 114941),
  (340, 115279, 115601),
  (341, 115963, 116293),
  (342, 116639, 116969),
  (343, 117307, 117659),
  (344, 118033, 118343),
  (345, 118681, 119027),
  (346, 119389, 119723),
  (347, 120067, 120413),
  (348, 120763, 121123),
  (349, 121453, 121843),
  (350, 122167, 122501)]

def table3 : List (ℕ × ℕ × ℕ) :=
  [(351, 122861, 123203),
  (352, 123553, 123911),
  (353, 124277, 124633),
  (354, 124979, 125329),
  (355, 125683, 126031),
  (356, 126397, 126739),
  (357, 127103, 127453),
  (358, 127807, 128173),
  (359, 128549, 128903),
  (360, 129263, 129607),
  (361, 129967, 130337),
  (362, 130687, 131059),
  (363, 131413, 131771),
  (364, 132137, 132499),
  (365, 132863, 133241),
  (366, 133597, 133963),
  (367, 134327, 134699),
  (368, 135059, 135427),
  (369, 135799, 136163),
  (370, 136531, 136943),
  (371, 137273, 137653),
  (372, 138041, 138389),
  (373, 138763, 139133),
  (374, 139511, 139883),
  (375, 140263, 140627)]

def table4 : List (ℕ × ℕ × ℕ) :=
  [(376, 141023, 141397),
  (377, 141761, 142151),
  (378, 142529, 142897),
  (379, 143263, 143651),
  (380, 144031, 144407),
  (381, 144791, 145177),
  (382, 145543, 145931),
  (383, 146309, 146701),
  (384, 147073, 147457),
  (385, 147853, 148229),
  (386, 148627, 148997),
  (387, 149393, 149771),
  (388, 150169, 150551),
  (389, 150959, 151337),
  (390, 151717, 152111),
  (391, 152501, 152897),
  (392, 153277, 153689),
  (393, 154057, 154459),
  (394, 154849, 155251),
  (395, 155653, 156041),
  (396, 156421, 156817),
  (397, 157217, 157627),
  (398, 158009, 158407),
  (399, 158803, 159209),
  (400, 159617, 160001)]

def table5 : List (ℕ × ℕ × ℕ) :=
  [(401, 160403, 160807),
  (402, 161221, 161611),
  (403, 162007, 162413),
  (404, 162821, 163223),
  (405, 163621, 164039),
  (406, 164431, 164837),
  (407, 165247, 165653),
  (408, 166063, 166471),
  (409, 166909, 167309),
  (410, 167711, 168109),
  (411, 168523, 168937),
  (412, 169339, 169751),
  (413, 170167, 170579),
  (414, 171007, 171401),
  (415, 171811, 172243),
  (416, 172643, 173059),
  (417, 173473, 173891),
  (418, 174311, 174737),
  (419, 175211, 175573),
  (420, 175991, 176401),
  (421, 176849, 177257),
  (422, 177677, 178091),
  (423, 178513, 178931),
  (424, 179357, 179779),
  (425, 180211, 180629)]

def table6 : List (ℕ × ℕ × ℕ) :=
  [(426, 181061, 181499),
  (427, 181903, 182333),
  (428, 182773, 183191),
  (429, 183637, 184043),
  (430, 184477, 184901),
  (431, 185359, 185767),
  (432, 186211, 186629),
  (433, 187067, 187507),
  (434, 187927, 188359),
  (435, 188791, 189229),
  (436, 189661, 190097),
  (437, 190537, 190979),
  (438, 191413, 191861),
  (439, 192307, 192737),
  (440, 193163, 193601),
  (441, 194057, 194483),
  (442, 194933, 195389),
  (443, 195809, 196271),
  (444, 196699, 197137),
  (445, 197597, 198031),
  (446, 198479, 198929),
  (447, 199373, 199811),
  (448, 200257, 200713),
  (449, 201163, 201611),
  (450, 202061, 202519)]

def table7 : List (ℕ × ℕ × ℕ) :=
  [(451, 202967, 203417),
  (452, 203857, 204311),
  (453, 204781, 205211),
  (454, 205663, 206123),
  (455, 206593, 207029),
  (456, 207481, 207941),
  (457, 208393, 208877),
  (458, 209311, 209767),
  (459, 210229, 210709),
  (460, 211151, 211619),
  (461, 212081, 212557),
  (462, 212987, 213449),
  (463, 213919, 214373),
  (464, 214849, 215297),
  (465, 215767, 216233),
  (466, 216703, 217157),
  (467, 217643, 218107),
  (468, 218579, 219031),
  (469, 219503, 219971),
  (470, 220447, 220901),
  (471, 221393, 221849),
  (472, 222317, 222787),
  (473, 223259, 223747),
  (474, 224209, 224677),
  (475, 225157, 225629)]

def table8 : List (ℕ × ℕ × ℕ) :=
  [(476, 226103, 226601),
  (477, 227053, 227531),
  (478, 228013, 228509),
  (479, 228983, 229459),
  (480, 229937, 230431),
  (481, 230891, 231367),
  (482, 231859, 232333),
  (483, 232811, 233293),
  (484, 233777, 234259),
  (485, 234743, 235231),
  (486, 235723, 236207),
  (487, 236699, 237173),
  (488, 237673, 238151),
  (489, 238639, 239137),
  (490, 239611, 240101),
  (491, 240599, 241093),
  (492, 241589, 242069),
  (493, 242591, 243073),
  (494, 243553, 244043),
  (495, 244547, 245029),
  (496, 245521, 246017),
  (497, 246523, 247031),
  (498, 247519, 248021),
  (499, 248509, 249017),
  (500, 249503, 250007)]

def table : List (ℕ × ℕ × ℕ) :=
  table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7 ++ table8

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table1_check : table1.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table1_cov :
    table1.map Prod.fst = List.range' 301 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table2_check : table2.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table2_cov :
    table2.map Prod.fst = List.range' 326 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table3_check : table3.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table3_cov :
    table3.map Prod.fst = List.range' 351 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table4_check : table4.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table4_cov :
    table4.map Prod.fst = List.range' 376 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table5_check : table5.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table5_cov :
    table5.map Prod.fst = List.range' 401 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table6_check : table6.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table6_cov :
    table6.map Prod.fst = List.range' 426 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table7_check : table7.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table7_cov :
    table7.map Prod.fst = List.range' 451 25 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table8_check : table8.all valid = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table8_cov :
    table8.map Prod.fst = List.range' 476 25 := by
  decide +kernel

theorem table_check : table.all valid = true := by
  unfold table
  rw [List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, table1_check, table2_check, table3_check, table4_check, table5_check, table6_check, table7_check, table8_check]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem table_cov :
    table.map Prod.fst = List.range' 301 200 := by
  unfold table
  rw [List.map_append, List.map_append, List.map_append, List.map_append, List.map_append, List.map_append, List.map_append, table1_cov, table2_cov, table3_cov, table4_cov, table5_cov, table6_cov, table7_cov, table8_cov]
  decide +kernel

theorem finite_range {n : ℕ} (h1 : 300 < n)
    (h2 : n ≤ 500) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  have hmem : n ∈ table.map Prod.fst := by
    rw [table_cov]
    exact List.mem_range'.mpr ⟨n - 301, by omega, by omega⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  have hv : valid e = true := by
    have := List.all_eq_true.mp table_check e he
    simpa using this
  obtain ⟨n, p, q⟩ := e
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hp, hq⟩, hlt1, hlt2, hlt3, hlt4⟩ := hv
  have hp' : p.Prime :=
    prime_of_isPrimeBool (by nlinarith) hp
  have hq' : q.Prime :=
    prime_of_isPrimeBool (by nlinarith) hq
  exact ⟨⟨p, hp', hlt1, hlt2⟩, ⟨q, hq', hlt3, hlt4⟩⟩

theorem criterion_one {n : ℕ} (hn : 3 ≤ n)
    (hp : (n ^ 2 - 1).Prime) (hq : (n ^ 2 + 1).Prime) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  have hsq : n ^ 2 = n * n := by ring
  have hmul : n * (n - 1) + n = n ^ 2 := by
    rw [Nat.mul_sub, mul_one, hsq]
    exact Nat.sub_add_cancel (Nat.le_mul_self n)
  have hmul2 : n * (n + 1) = n ^ 2 + n := by ring
  refine ⟨⟨n ^ 2 - 1, hp, by omega, by omega⟩,
    ⟨n ^ 2 + 1, hq, by omega, by omega⟩⟩

theorem criterion_two {n : ℕ} (hn : 3 ≤ n)
    (hp : (n ^ 2 - 2).Prime) (hq : (n ^ 2 + 2).Prime) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  have hsq : n ^ 2 = n * n := by ring
  have hmul : n * (n - 1) + n = n ^ 2 := by
    rw [Nat.mul_sub, mul_one, hsq]
    exact Nat.sub_add_cancel (Nat.le_mul_self n)
  have hmul2 : n * (n + 1) = n ^ 2 + n := by ring
  refine ⟨⟨n ^ 2 - 2, hp, by omega, by omega⟩,
    ⟨n ^ 2 + 2, hq, by omega, by omega⟩⟩

theorem necessary_of_witness {n p q : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hq : q.Prime)
    (h1 : n * (n - 1) < p) (h2 : p < n ^ 2)
    (h3 : n ^ 2 < q) (h4 : q < n * (n + 1)) :
    Odd p ∧ Odd q ∧ 2 ≤ q - p := by
  have hsq : n ^ 2 = n * n := by ring
  have hmul : n * (n - 1) + n = n ^ 2 := by
    rw [Nat.mul_sub, mul_one, hsq]
    exact Nat.sub_add_cancel (Nat.le_mul_self n)
  have hmul2 : n * (n + 1) = n ^ 2 + n := by ring
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  have hge : 2 ≤ n * (n - 1) := by
    have := Nat.mul_le_mul hn (show 1 ≤ n - 1 by omega); omega
  have hp2 : p ≠ 2 := Nat.ne_of_gt (by omega)
  have hq2 : q ≠ 2 := Nat.ne_of_gt (by omega)
  have hpo := hp.odd_of_ne_two hp2
  have hqo := hq.odd_of_ne_two hq2
  obtain ⟨a, ha⟩ := hpo
  obtain ⟨b, hb⟩ := hqo
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, by omega⟩

theorem H2_subcase {n : ℕ} (h1 : 300 < n)
    (h2 : n ≤ 500) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) :=
  finite_range h1 h2

#print axioms finite_range
#print axioms criterion_one
#print axioms criterion_two
#print axioms necessary_of_witness
#print axioms H2_subcase
#print axioms table1_check
#print axioms table1_cov

end OeisA008621
