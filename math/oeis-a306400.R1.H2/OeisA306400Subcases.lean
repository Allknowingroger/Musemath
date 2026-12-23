import Mathlib.Tactic

/-!
# oeis-a306400.R1.H2 — subcases (explicitly non-progress)

Stated H2: for prime `p > 1000` with
`p % 6 = 5`, there is a prime `q` with
`p + q ^ 2 - 1` and `p + q ^ 2 + 1` prime.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (first easy candidate in
scout batch a, taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for `1000 < p ≤ 1492`, by a
  492-entry witness table over
  `p = 1001..1492` in four chunks of 123,
  kernel-checked validity and coverage
  (dummy entries where `p` composite or
  `p % 6 ≠ 5`); primality by own trial
  division (divisors `2..210`, soundness
  proved, adapted from my own earlier entry
  oeis-a308416.R1.H2), `q ≤ 199` in range;
* criterion: any such prime `q` gives the
  conclusion;
* necessary conditions: any witness `q`
  is odd or `q = 2`, and `p + q ^ 2 - 1`
  exceeds `p`.

`p > 1492` outside the criterion and full H2
are untouched. Explicitly non-progress.
Definitions standard (`Nat.Prime`).
No `sorry`/`native_decide` (words in comment only).
maxRecDepth and decide +kernel disclosed.
-/

namespace OeisA306400Sub

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 209)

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
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 44100)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 210 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 209 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 209).Pairwise (· ≤ ·) := by decide
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Certificate entry `(p, q)`. -/
abbrev Entry := ℕ × ℕ × ℕ

def entryOk (e : Entry) : Bool :=
  if e.2.1 = 1 then
    decide (e.2.2 ≤ 199) && isPrimeBool e.2.2 &&
      isPrimeBool (e.1 + e.2.2 ^ 2 - 1) &&
      isPrimeBool (e.1 + e.2.2 ^ 2 + 1)
  else
    decide (e.1 % 6 ≠ 5 ∨
      (1 < e.2.2 ∧ e.2.2 < e.1 ∧ e.1 % e.2.2 = 0))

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

def table1 : List Entry := [(1001, 0, 7), (1002, 0, 0), (1003, 0, 0), (1004, 0, 0), (1005, 0, 0), (1006, 0, 0), (1007, 0, 19), (1008, 0, 0), (1009, 0, 0), (1010, 0, 0), (1011, 0, 0), (1012, 0, 0), (1013, 1, 7), (1014, 0, 0), (1015, 0, 0), (1016, 0, 0), (1017, 0, 0), (1018, 0, 0), (1019, 1, 97), (1020, 0, 0), (1021, 0, 0), (1022, 0, 0), (1023, 0, 0), (1024, 0, 0), (1025, 0, 5), (1026, 0, 0), (1027, 0, 0), (1028, 0, 0), (1029, 0, 0), (1030, 0, 0), (1031, 1, 11), (1032, 0, 0), (1033, 0, 0), (1034, 0, 0), (1035, 0, 0), (1036, 0, 0), (1037, 0, 17), (1038, 0, 0), (1039, 0, 0), (1040, 0, 0), (1041, 0, 0), (1042, 0, 0), (1043, 0, 7), (1044, 0, 0), (1045, 0, 0), (1046, 0, 0), (1047, 0, 0), (1048, 0, 0), (1049, 1, 41), (1050, 0, 0), (1051, 0, 0), (1052, 0, 0), (1053, 0, 0), (1054, 0, 0), (1055, 0, 5), (1056, 0, 0), (1057, 0, 0), (1058, 0, 0), (1059, 0, 0), (1060, 0, 0), (1061, 1, 13), (1062, 0, 0), (1063, 0, 0), (1064, 0, 0), (1065, 0, 0), (1066, 0, 0), (1067, 0, 11), (1068, 0, 0), (1069, 0, 0), (1070, 0, 0), (1071, 0, 0), (1072, 0, 0), (1073, 0, 29), (1074, 0, 0), (1075, 0, 0), (1076, 0, 0), (1077, 0, 0), (1078, 0, 0), (1079, 0, 13), (1080, 0, 0), (1081, 0, 0), (1082, 0, 0), (1083, 0, 0), (1084, 0, 0), (1085, 0, 5), (1086, 0, 0), (1087, 0, 0), (1088, 0, 0), (1089, 0, 0), (1090, 0, 0), (1091, 1, 19), (1092, 0, 0), (1093, 0, 0), (1094, 0, 0), (1095, 0, 0), (1096, 0, 0), (1097, 1, 199), (1098, 0, 0), (1099, 0, 0), (1100, 0, 0), (1101, 0, 0), (1102, 0, 0), (1103, 1, 7), (1104, 0, 0), (1105, 0, 0), (1106, 0, 0), (1107, 0, 0), (1108, 0, 0), (1109, 1, 11), (1110, 0, 0), (1111, 0, 0), (1112, 0, 0), (1113, 0, 0), (1114, 0, 0), (1115, 0, 5), (1116, 0, 0), (1117, 0, 0), (1118, 0, 0), (1119, 0, 0), (1120, 0, 0), (1121, 0, 19), (1122, 0, 0), (1123, 0, 0)]

def table2 : List Entry := [(1124, 0, 0), (1125, 0, 0), (1126, 0, 0), (1127, 0, 7), (1128, 0, 0), (1129, 0, 0), (1130, 0, 0), (1131, 0, 0), (1132, 0, 0), (1133, 0, 11), (1134, 0, 0), (1135, 0, 0), (1136, 0, 0), (1137, 0, 0), (1138, 0, 0), (1139, 0, 17), (1140, 0, 0), (1141, 0, 0), (1142, 0, 0), (1143, 0, 0), (1144, 0, 0), (1145, 0, 5), (1146, 0, 0), (1147, 0, 0), (1148, 0, 0), (1149, 0, 0), (1150, 0, 0), (1151, 1, 13), (1152, 0, 0), (1153, 0, 0), (1154, 0, 0), (1155, 0, 0), (1156, 0, 0), (1157, 0, 13), (1158, 0, 0), (1159, 0, 0), (1160, 0, 0), (1161, 0, 0), (1162, 0, 0), (1163, 1, 17), (1164, 0, 0), (1165, 0, 0), (1166, 0, 0), (1167, 0, 0), (1168, 0, 0), (1169, 0, 7), (1170, 0, 0), (1171, 0, 0), (1172, 0, 0), (1173, 0, 0), (1174, 0, 0), (1175, 0, 5), (1176, 0, 0), (1177, 0, 0), (1178, 0, 0), (1179, 0, 0), (1180, 0, 0), (1181, 1, 7), (1182, 0, 0), (1183, 0, 0), (1184, 0, 0), (1185, 0, 0), (1186, 0, 0), (1187, 1, 29), (1188, 0, 0), (1189, 0, 0), (1190, 0, 0), (1191, 0, 0), (1192, 0, 0), (1193, 1, 17), (1194, 0, 0), (1195, 0, 0), (1196, 0, 0), (1197, 0, 0), (1198, 0, 0), (1199, 0, 11), (1200, 0, 0), (1201, 0, 0), (1202, 0, 0), (1203, 0, 0), (1204, 0, 0), (1205, 0, 5), (1206, 0, 0), (1207, 0, 0), (1208, 0, 0), (1209, 0, 0), (1210, 0, 0), (1211, 0, 7), (1212, 0, 0), (1213, 0, 0), (1214, 0, 0), (1215, 0, 0), (1216, 0, 0), (1217, 1, 79), (1218, 0, 0), (1219, 0, 0), (1220, 0, 0), (1221, 0, 0), (1222, 0, 0), (1223, 1, 37), (1224, 0, 0), (1225, 0, 0), (1226, 0, 0), (1227, 0, 0), (1228, 0, 0), (1229, 1, 7), (1230, 0, 0), (1231, 0, 0), (1232, 0, 0), (1233, 0, 0), (1234, 0, 0), (1235, 0, 5), (1236, 0, 0), (1237, 0, 0), (1238, 0, 0), (1239, 0, 0), (1240, 0, 0), (1241, 0, 17), (1242, 0, 0), (1243, 0, 0), (1244, 0, 0), (1245, 0, 0), (1246, 0, 0)]

def table3 : List Entry := [(1247, 0, 29), (1248, 0, 0), (1249, 0, 0), (1250, 0, 0), (1251, 0, 0), (1252, 0, 0), (1253, 0, 7), (1254, 0, 0), (1255, 0, 0), (1256, 0, 0), (1257, 0, 0), (1258, 0, 0), (1259, 1, 13), (1260, 0, 0), (1261, 0, 0), (1262, 0, 0), (1263, 0, 0), (1264, 0, 0), (1265, 0, 5), (1266, 0, 0), (1267, 0, 0), (1268, 0, 0), (1269, 0, 0), (1270, 0, 0), (1271, 0, 31), (1272, 0, 0), (1273, 0, 0), (1274, 0, 0), (1275, 0, 0), (1276, 0, 0), (1277, 1, 5), (1278, 0, 0), (1279, 0, 0), (1280, 0, 0), (1281, 0, 0), (1282, 0, 0), (1283, 1, 13), (1284, 0, 0), (1285, 0, 0), (1286, 0, 0), (1287, 0, 0), (1288, 0, 0), (1289, 1, 29), (1290, 0, 0), (1291, 0, 0), (1292, 0, 0), (1293, 0, 0), (1294, 0, 0), (1295, 0, 5), (1296, 0, 0), (1297, 0, 0), (1298, 0, 0), (1299, 0, 0), (1300, 0, 0), (1301, 1, 29), (1302, 0, 0), (1303, 0, 0), (1304, 0, 0), (1305, 0, 0), (1306, 0, 0), (1307, 1, 11), (1308, 0, 0), (1309, 0, 0), (1310, 0, 0), (1311, 0, 0), (1312, 0, 0), (1313, 0, 13), (1314, 0, 0), (1315, 0, 0), (1316, 0, 0), (1317, 0, 0), (1318, 0, 0), (1319, 1, 13), (1320, 0, 0), (1321, 0, 0), (1322, 0, 0), (1323, 0, 0), (1324, 0, 0), (1325, 0, 5), (1326, 0, 0), (1327, 0, 0), (1328, 0, 0), (1329, 0, 0), (1330, 0, 0), (1331, 0, 11), (1332, 0, 0), (1333, 0, 0), (1334, 0, 0), (1335, 0, 0), (1336, 0, 0), (1337, 0, 7), (1338, 0, 0), (1339, 0, 0), (1340, 0, 0), (1341, 0, 0), (1342, 0, 0), (1343, 0, 17), (1344, 0, 0), (1345, 0, 0), (1346, 0, 0), (1347, 0, 0), (1348, 0, 0), (1349, 0, 19), (1350, 0, 0), (1351, 0, 0), (1352, 0, 0), (1353, 0, 0), (1354, 0, 0), (1355, 0, 5), (1356, 0, 0), (1357, 0, 0), (1358, 0, 0), (1359, 0, 0), (1360, 0, 0), (1361, 1, 11), (1362, 0, 0), (1363, 0, 0), (1364, 0, 0), (1365, 0, 0), (1366, 0, 0), (1367, 1, 11), (1368, 0, 0), (1369, 0, 0)]

def table4 : List Entry := [(1370, 0, 0), (1371, 0, 0), (1372, 0, 0), (1373, 1, 47), (1374, 0, 0), (1375, 0, 0), (1376, 0, 0), (1377, 0, 0), (1378, 0, 0), (1379, 0, 7), (1380, 0, 0), (1381, 0, 0), (1382, 0, 0), (1383, 0, 0), (1384, 0, 0), (1385, 0, 5), (1386, 0, 0), (1387, 0, 0), (1388, 0, 0), (1389, 0, 0), (1390, 0, 0), (1391, 0, 13), (1392, 0, 0), (1393, 0, 0), (1394, 0, 0), (1395, 0, 0), (1396, 0, 0), (1397, 0, 11), (1398, 0, 0), (1399, 0, 0), (1400, 0, 0), (1401, 0, 0), (1402, 0, 0), (1403, 0, 23), (1404, 0, 0), (1405, 0, 0), (1406, 0, 0), (1407, 0, 0), (1408, 0, 0), (1409, 1, 17), (1410, 0, 0), (1411, 0, 0), (1412, 0, 0), (1413, 0, 0), (1414, 0, 0), (1415, 0, 5), (1416, 0, 0), (1417, 0, 0), (1418, 0, 0), (1419, 0, 0), (1420, 0, 0), (1421, 0, 7), (1422, 0, 0), (1423, 0, 0), (1424, 0, 0), (1425, 0, 0), (1426, 0, 0), (1427, 1, 5), (1428, 0, 0), (1429, 0, 0), (1430, 0, 0), (1431, 0, 0), (1432, 0, 0), (1433, 1, 7), (1434, 0, 0), (1435, 0, 0), (1436, 0, 0), (1437, 0, 0), (1438, 0, 0), (1439, 1, 7), (1440, 0, 0), (1441, 0, 0), (1442, 0, 0), (1443, 0, 0), (1444, 0, 0), (1445, 0, 5), (1446, 0, 0), (1447, 0, 0), (1448, 0, 0), (1449, 0, 0), (1450, 0, 0), (1451, 1, 13), (1452, 0, 0), (1453, 0, 0), (1454, 0, 0), (1455, 0, 0), (1456, 0, 0), (1457, 0, 31), (1458, 0, 0), (1459, 0, 0), (1460, 0, 0), (1461, 0, 0), (1462, 0, 0), (1463, 0, 7), (1464, 0, 0), (1465, 0, 0), (1466, 0, 0), (1467, 0, 0), (1468, 0, 0), (1469, 0, 13), (1470, 0, 0), (1471, 0, 0), (1472, 0, 0), (1473, 0, 0), (1474, 0, 0), (1475, 0, 5), (1476, 0, 0), (1477, 0, 0), (1478, 0, 0), (1479, 0, 0), (1480, 0, 0), (1481, 1, 43), (1482, 0, 0), (1483, 0, 0), (1484, 0, 0), (1485, 0, 0), (1486, 0, 0), (1487, 1, 11), (1488, 0, 0), (1489, 0, 0), (1490, 0, 0), (1491, 0, 0), (1492, 0, 0)]

set_option maxRecDepth 1000000 in
theorem table1_check : allEntries table1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table2_check : allEntries table2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table3_check : allEntries table3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem table4_check : allEntries table4 = true := by decide +kernel

theorem table1_cov : table1.map Prod.fst = List.range' 1001 123 := by decide +kernel
theorem table2_cov : table2.map Prod.fst = List.range' 1124 123 := by decide +kernel
theorem table3_cov : table3.map Prod.fst = List.range' 1247 123 := by decide +kernel
theorem table4_cov : table4.map Prod.fst = List.range' 1370 123 := by decide +kernel

theorem mem_table {p : ℕ} (h1 : 1000 < p) (h2 : p ≤ 1492) :
    ∃ t q, (p, t, q) ∈ table1 ∨ (p, t, q) ∈ table2 ∨
      (p, t, q) ∈ table3 ∨ (p, t, q) ∈ table4 := by
  have hmem : p ∈ List.range' 1001 492 :=
    List.mem_range'.mpr ⟨p - 1001, by omega, by omega⟩
  have hcov : (table1 ++ table2 ++ table3 ++ table4).map Prod.fst =
      List.range' 1001 492 := by
    rw [List.map_append, List.map_append, List.map_append,
      table1_cov, table2_cov, table3_cov, table4_cov]
    decide +kernel
  rw [← hcov] at hmem
  obtain ⟨e, he, hfst⟩ := List.mem_map.mp hmem
  refine ⟨e.2.1, e.2.2, ?_⟩
  have he' : e = (p, e.2.1, e.2.2) := Prod.ext hfst rfl
  rw [he'] at he
  simpa using he

theorem conclusion_of_entryOk {p t q : ℕ}
    (hp : p.Prime) (h6 : p % 6 = 5) (hp2 : p ≤ 1492)
    (h : entryOk (p, t, q) = true) :
    ∃ q, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧
      Nat.Prime (p + q ^ 2 + 1) := by
  by_cases ht : t = 1
  · subst ht
    simp only [entryOk, if_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    refine ⟨q, prime_of_isPrimeBool (by omega) h.1.1.2,
      prime_of_isPrimeBool (by have hq2 : q ^ 2 ≤ 199 ^ 2 := Nat.pow_le_pow_left h.1.1.1 2; omega) h.1.2,
      prime_of_isPrimeBool (by have hq2 : q ^ 2 ≤ 199 ^ 2 := Nat.pow_le_pow_left h.1.1.1 2; omega) h.2⟩
  · simp only [entryOk, ht, if_false, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2, h3⟩
    · exact absurd h6 h
    · exfalso
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
      · omega
      · omega

theorem finite_range {p : ℕ} (h1 : 1000 < p) (h2 : p ≤ 1492)
    (hp : Nat.Prime p) (h6 : p % 6 = 5) :
    ∃ q, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧
      Nat.Prime (p + q ^ 2 + 1) := by
  obtain ⟨t, q, hq⟩ := mem_table h1 h2
  rcases hq with hq | hq | hq | hq
  · exact conclusion_of_entryOk hp h6 h2
      (entryOk_of_mem table1_check hq)
  · exact conclusion_of_entryOk hp h6 h2
      (entryOk_of_mem table2_check hq)
  · exact conclusion_of_entryOk hp h6 h2
      (entryOk_of_mem table3_check hq)
  · exact conclusion_of_entryOk hp h6 h2
      (entryOk_of_mem table4_check hq)

theorem criterion {p q : ℕ} (hq : Nat.Prime q)
    (h1 : Nat.Prime (p + q ^ 2 - 1))
    (h2 : Nat.Prime (p + q ^ 2 + 1)) :
    ∃ q, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧
      Nat.Prime (p + q ^ 2 + 1) :=
  ⟨q, hq, h1, h2⟩

theorem necessary_of_witness {p q : ℕ} (hq : Nat.Prime q)
    (h1 : Nat.Prime (p + q ^ 2 - 1)) :
    (q = 2 ∨ Odd q) ∧ p ≤ p + q ^ 2 - 1 := by
  constructor
  · by_cases h : q = 2
    · exact Or.inl h
    · exact Or.inr (hq.odd_of_ne_two h)
  · have hsq : 0 < q ^ 2 := pow_pos hq.pos 2
    omega

theorem h2_subcase {p : ℕ} (h1 : 1000 < p) (h2 : p ≤ 1492)
    (hp : Nat.Prime p) (h6 : p % 6 = 5) :
    ∃ q, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧
      Nat.Prime (p + q ^ 2 + 1) :=
  finite_range h1 h2 hp h6

#print axioms finite_range
#print axioms criterion
#print axioms necessary_of_witness
#print axioms h2_subcase
#print axioms table1_check
#print axioms table1_cov

end OeisA306400Sub
