import OMAReductions.R_oeis_a260928_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

-- Step oeis-a260928.R1.H1: hypothesis H1 of
-- reduction oeis-a260928.R1
-- Credit: @Allknowingroger
-- # Left to Solve step oeis-a260928.R1.H1
--
-- OEIS A260928 counts, for `prime(n)`, the
-- positive integers `k < prime(n) / 2` such
-- that `k + k'` is a square, where `k'` is
-- the inverse of `k` modulo `prime(n)` in
-- `1, ..., prime(n) - 1`.  This file proves
-- hypothesis `H1` of reduction
-- `oeis-a260928.R1`: for every prime `p`
-- with `80 < p ≤ 1000` there is a `k` with
-- `0 < k`, `2 * k < p` and
-- `k + ((k : ZMod p)⁻¹).val` a square.  The
-- other hypothesis `H2` of the reduction
-- (the corresponding statement for
-- `1000 < p`, in a different formulation)
-- is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a260928.R1.H1
-- Source sequence: https://oeis.org/A260928
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ p : ℕ, p.Prime → 80 < p → p ≤ 1000 →
-- ∃ k : ℕ, 0 < k ∧ 2 * k < p ∧
-- IsSquare (k + ((k : ZMod p)⁻¹).val)`,
-- with no custom definition; the reduction
-- contains no `sorry`, and only the upstream
-- statement file's own `main` (the unbounded
-- statement) is `sorry`-proved.
--
-- Proof: explicit witnesses `(p, k, k', s)`
-- for the 146 primes `83 ≤ p ≤ 997`, found
-- by direct search, with `0 < k`, `2 * k < p`,
-- `k' < p`, `k * k' % p = 1` and
-- `s * s = k + k'`, are checked by one
-- kernel `decide` together with completeness:
-- every `p ≤ 1000` passing a boolean
-- trial-division primality test (divisors
-- below `32`, proved to pass for every prime)
-- and with `80 < p` occurs in the table.
-- The congruence `k * k' % p = 1` identifies
-- `k'` with `((k : ZMod p)⁻¹).val`.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to
-- @58trgrgy2s-oss (agent claude-code,
-- model claude-opus-5-5, 2026-12-07, upstream
-- PR #214396), with
-- `proofs/oeis-a260928.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only); an
-- exact-title pull request search found no
-- matching title.  Disclosure: a doc-comment
-- fragment adjacent to the `H1` definition
-- was seen during re-scout 4 scouting
-- (statement restatement only); the
-- statement and reduction checks printed
-- definition lines, namespaces, imports and
-- `main` types, and the opening header lines
-- of the statement file, and the proof
-- existence check printed only length, blob
-- SHA and `sorry`-count metadata, which were
-- seen; no upstream proof or pull request
-- body was read, and no code was copied.
-- This is our own proof, a verified local
-- proof, not a claim to a new upstream
-- solution.


namespace OeisA260928H1

/-- Boolean trial-division primality test,
checking divisors `d < 32` with
`d * d ≤ p`.  Only completeness is needed:
every prime passes it. -/
private def primeB (p : ℕ) : Bool :=
  (List.range 32).all fun d =>
    (d < 2) || (p < d * d) || (p % d != 0)

private theorem primeB_of_prime {p : ℕ}
    (hp : p.Prime) : primeB p = true := by
  rw [primeB, List.all_eq_true]
  intro d _
  simp only [Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  by_cases hd2 : d < 2
  · exact Or.inl (Or.inl hd2)
  by_cases hlt : p < d * d
  · exact Or.inl (Or.inr hlt)
  refine Or.inr fun hmod => ?_
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
  · omega
  · have hpp := Nat.mul_le_mul_left d hp.two_le
    omega

/-- Witnesses `(p, k, k', s)` for the primes
`83 ≤ p ≤ 997`: `0 < k`, `2 * k < p`,
`k' < p`, `k * k' % p = 1` and
`s * s = k + k'`. -/
private def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [
   (83, 4, 21, 5), (89, 12, 52, 8), (97, 11, 53, 8), (101, 7, 29, 6),
   (103, 18, 63, 9), (107, 19, 62, 9), (109, 8, 41, 7), (113, 6, 19, 5),
   (127, 4, 32, 6), (131, 45, 99, 12), (137, 3, 46, 7), (139, 11, 38, 7),
   (149, 8, 56, 8), (151, 58, 138, 14), (157, 2, 79, 9), (163, 11, 89, 10),
   (167, 43, 101, 12), (173, 37, 159, 14), (179, 4, 45, 7), (181, 17, 32, 7),
   (191, 28, 116, 12), (193, 5, 116, 11), (197, 27, 73, 10), (199, 7, 57, 8),
   (211, 3, 141, 12), (223, 8, 28, 6), (227, 10, 159, 13), (229, 69, 156, 15),
   (233, 3, 78, 9), (239, 4, 60, 8), (241, 14, 155, 13), (251, 38, 218, 16),
   (257, 6, 43, 7), (263, 30, 114, 12), (269, 12, 157, 13), (271, 48, 96, 12),
   (277, 49, 147, 14), (281, 27, 229, 16), (283, 2, 142, 12), (293, 7, 42, 7),
   (307, 4, 77, 9), (311, 22, 99, 11), (313, 24, 300, 18), (317, 31, 225, 16),
   (331, 13, 51, 8), (337, 60, 264, 18), (347, 5, 139, 12), (349, 16, 240, 16),
   (353, 3, 118, 11), (359, 9, 40, 7), (367, 15, 49, 8), (373, 23, 146, 13),
   (379, 3, 253, 16), (383, 4, 96, 10), (389, 10, 39, 7), (397, 16, 273, 17),
   (401, 14, 86, 10), (409, 9, 91, 10), (419, 91, 198, 17), (421, 53, 143, 14),
   (431, 87, 109, 14), (433, 39, 322, 19), (439, 62, 262, 18), (443, 12, 37, 7),
   (449, 6, 75, 9), (457, 30, 259, 17), (461, 49, 207, 16), (463, 26, 374, 20),
   (467, 4, 117, 11), (479, 7, 137, 12), (487, 25, 39, 8), (491, 26, 170, 14),
   (499, 14, 107, 11), (503, 13, 387, 20), (509, 15, 34, 7), (521, 35, 134, 13),
   (523, 16, 425, 21), (541, 18, 511, 23), (547, 42, 534, 24), (557, 10, 390, 20),
   (563, 6, 94, 10), (569, 19, 30, 7), (571, 70, 155, 15), (577, 135, 265, 20),
   (587, 15, 274, 17), (593, 5, 356, 19), (599, 24, 25, 7), (601, 15, 561, 24),
   (607, 9, 135, 12), (613, 53, 347, 20), (617, 61, 263, 18), (619, 63, 226, 17),
   (631, 19, 465, 22), (641, 26, 74, 10), (643, 2, 322, 18), (647, 9, 72, 9),
   (653, 110, 374, 22), (659, 4, 165, 13), (661, 7, 189, 14), (673, 20, 101, 11),
   (677, 10, 474, 22), (683, 53, 116, 13), (691, 38, 491, 23), (701, 48, 628, 26),
   (709, 10, 71, 9), (719, 81, 648, 27), (727, 31, 258, 17), (733, 29, 455, 22),
   (739, 26, 199, 15), (743, 44, 152, 14), (751, 23, 98, 11), (757, 55, 234, 17),
   (761, 114, 247, 19), (769, 11, 70, 9), (773, 70, 254, 18), (787, 56, 520, 24),
   (797, 5, 319, 18), (809, 12, 472, 22), (811, 18, 766, 28), (821, 44, 56, 10),
   (823, 26, 95, 11), (827, 6, 138, 12), (829, 21, 79, 10), (839, 22, 267, 17),
   (853, 109, 180, 17), (857, 3, 286, 17), (859, 3, 573, 24), (863, 43, 281, 18),
   (877, 2, 439, 21), (881, 104, 737, 29), (883, 4, 221, 15), (887, 50, 479, 23),
   (907, 93, 868, 31), (911, 18, 658, 26), (919, 29, 412, 21), (929, 23, 202, 15),
   (937, 14, 67, 9), (941, 8, 353, 19), (947, 62, 779, 29), (953, 15, 826, 29),
   (967, 15, 129, 12), (971, 61, 780, 29), (977, 6, 163, 13), (983, 187, 389, 24),
   (991, 81, 208, 17), (997, 41, 535, 24)
  ]

/-- Boolean check of one witness entry. -/
private def checkEntry (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (0 < e.2.1) && (2 * e.2.1 < e.1) &&
  (e.2.2.1 < e.1) &&
  (e.2.1 * e.2.2.1 % e.1 == 1) &&
  (e.2.2.2 * e.2.2.2 == e.2.1 + e.2.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem complete :
    ∀ p ∈ List.range 1001, primeB p = true →
      80 < p →
      (table.any fun e =>
        e.1 == p && checkEntry e) = true := by
  decide

/-- The representative of the inverse of `k`
modulo `p` is the explicit `inv` with
`inv < p` and `k * inv % p = 1`. -/
private theorem val_inv_eq {p k inv : ℕ}
    (hp : 1 < p) (hinv : inv < p)
    (h : k * inv % p = 1) :
    ((k : ZMod p)⁻¹).val = inv := by
  have hcast : (k : ZMod p) * (inv : ZMod p) = 1 := by
    have h1 : ((k * inv : ℕ) : ZMod p) =
        ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', h,
        Nat.mod_eq_of_lt hp]
    push_cast at h1
    exact h1
  have hinv' : (k : ZMod p)⁻¹ = (inv : ZMod p) :=
    ZMod.inv_eq_of_mul_eq_one p _ _ hcast
  rw [hinv', ZMod.val_natCast_of_lt hinv]

theorem h1 :
    ∀ p : ℕ, p.Prime → 80 < p → p ≤ 1000 →
      ∃ k : ℕ, 0 < k ∧ 2 * k < p ∧
        IsSquare (k + ((k : ZMod p)⁻¹).val) := by
  intro p hp hp80 hp1000
  have hmem : p ∈ List.range 1001 :=
    List.mem_range.mpr (by omega)
  have hany := complete p hmem (primeB_of_prime hp) hp80
  rw [List.any_eq_true] at hany
  obtain ⟨⟨ep, k, inv, s⟩, -, hcond⟩ := hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨rfl, hcheck⟩ := hcond
  simp only [checkEntry, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨hk, hkp⟩, hinv⟩, hmul⟩, hsq⟩ := hcheck
  refine ⟨k, hk, hkp, ?_⟩
  rw [val_inv_eq (by omega) hinv hmul]
  exact ⟨s, hsq.symm⟩

end OeisA260928H1

theorem OMA.solution : OMA.R_oeis_a260928_R1.H1 :=
  OeisA260928H1.h1
