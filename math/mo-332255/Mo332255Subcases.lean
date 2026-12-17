import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

/-!
# mo-332255 subcases (honestly non-progress)

Target (open): for every prime `p > 5` there are a prime `q < p` and `m` with
`m ^ 2 < p` and `q * m ^ 2 ≡ 1 [MOD p]` (the inverse of `q` modulo `p` is the
integer square `m ^ 2`).

Proved here, independently:
* the finite range `5 < p ≤ 300`, by an explicit witness table checked in the
  kernel (`decide`, no `native_decide`);
* an elementary divisor criterion and the family `p = q * m ^ 2 - 1` prime.

The general conjecture is untouched. Crowding unverified (desk metadata carries
no open-PR count for this route; othersWorking 0 at lease); handoff/review
bodies not read or used; nothing submitted upstream.
-/

namespace Mo332255Subcases

/-- Explicit witnesses `(p, q, m)` for every prime `5 < p ≤ 300`. -/
def witnesses : List (ℕ × ℕ × ℕ) :=
  [
    (7, 2, 2), (11, 3, 2), (13, 3, 3), (17, 13, 2), (19, 5, 2), (23, 13, 4),
    (29, 13, 3), (31, 7, 3), (37, 7, 4), (41, 31, 2), (43, 11, 2), (47, 3, 4),
    (53, 17, 5), (59, 41, 6), (61, 5, 7), (67, 17, 2), (71, 2, 6), (73, 71, 6),
    (79, 5, 4), (83, 37, 3), (89, 67, 2), (97, 73, 2), (101, 19, 4), (103, 23, 3),
    (107, 3, 6), (109, 97, 3), (113, 83, 8), (127, 113, 3), (131, 41, 4), (137, 103, 2),
    (139, 31, 3), (149, 29, 6), (151, 37, 7), (157, 11, 10), (163, 41, 2), (167, 107, 8),
    (173, 149, 6), (179, 43, 5), (181, 29, 5), (191, 107, 5), (193, 43, 3), (197, 37, 4),
    (199, 2, 10), (211, 53, 2), (223, 31, 6), (227, 101, 3), (229, 43, 4), (233, 7, 10),
    (239, 17, 15), (241, 181, 2), (251, 241, 5), (257, 193, 2), (263, 37, 8), (269, 11, 7),
    (271, 241, 3), (277, 13, 8), (281, 211, 2), (283, 71, 2), (293, 211, 5)
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Every table entry really is a witness for its prime. -/
theorem witnesses_properties :
    ∀ t ∈ witnesses,
      t.2.1.Prime ∧ t.2.1 < t.1 ∧ t.2.2 ^ 2 < t.1 ∧
        t.2.1 * t.2.2 ^ 2 % t.1 = 1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The table covers every prime `5 < p ≤ 300`. -/
theorem witnesses_cover :
    ∀ p ∈ List.range 301, p.Prime → 5 < p →
      witnesses.any (fun t => t.1 == p) = true := by
  decide

/-- Finite range of the target: all primes `5 < p ≤ 300`. -/
theorem finite_range {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (h300 : p ≤ 300) :
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ m ^ 2 < p ∧ q * m ^ 2 ≡ 1 [MOD p] := by
  have hmem : p ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hcov := witnesses_cover p hmem hp h5
  rw [List.any_eq_true] at hcov
  obtain ⟨t, htmem, ht⟩ := hcov
  obtain ⟨a, q, m⟩ := t
  simp only [beq_iff_eq] at ht
  rw [ht] at htmem
  have hprop := witnesses_properties (p, q, m) htmem
  refine ⟨q, m, hprop.1, hprop.2.1, hprop.2.2.1, ?_⟩
  show q * m ^ 2 % p = 1 % p
  rw [hprop.2.2.2]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Divisor criterion: if `p ∣ q * m ^ 2 - 1` with `q` prime below `p` and
`m ^ 2 < p`, then `q, m` witness the target for `p`. -/
theorem of_dvd {p q m : ℕ} (hq : q.Prime) (hqp : q < p) (hm : m ^ 2 < p)
    (hdvd : p ∣ q * m ^ 2 - 1) (hpos : 1 ≤ q * m ^ 2) :
    ∃ q' m' : ℕ, q'.Prime ∧ q' < p ∧ m' ^ 2 < p ∧ q' * m' ^ 2 ≡ 1 [MOD p] :=
  ⟨q, m, hq, hqp, hm, ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm⟩

/-- The `m = 2` criterion: if a prime `q < p` satisfies `p ∣ 4 * q - 1`
(and `p > 5`), then `q, 2` witness the target for `p`. -/
theorem of_dvd_four {p q : ℕ} (_hp : p.Prime) (h5 : 5 < p) (hq : q.Prime)
    (hqp : q < p) (hdvd : p ∣ 4 * q - 1) :
    ∃ q' m' : ℕ, q'.Prime ∧ q' < p ∧ m' ^ 2 < p ∧ q' * m' ^ 2 ≡ 1 [MOD p] := by
  apply of_dvd (m := 2) hq hqp (by norm_num; omega) _ (by have := hq.two_le; omega)
  have : q * 2 ^ 2 = 4 * q := by rw [show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_comm]
  rw [this]
  exact hdvd

/-- Elementary family: if `q` is prime, `1 < m`, and `p = q * m ^ 2 - 1` is
prime, then `q, m` witness the target for `p` (and `p > 5`). -/
theorem family {q m : ℕ} (hq : q.Prime) (hm : 1 < m)
    (_hp : (q * m ^ 2 - 1).Prime) :
    5 < q * m ^ 2 - 1 ∧
      ∃ q' m' : ℕ, q'.Prime ∧ q' < q * m ^ 2 - 1 ∧
        m' ^ 2 < q * m ^ 2 - 1 ∧ q' * m' ^ 2 ≡ 1 [MOD q * m ^ 2 - 1] := by
  have hq2 : 2 ≤ q := hq.two_le
  have hm2 : 4 ≤ m ^ 2 := by have h := Nat.pow_le_pow_left (show 2 ≤ m by omega) 2; norm_num at h; exact h
  have hprod : 8 ≤ q * m ^ 2 := Nat.mul_le_mul hq2 hm2
  have hqle : q * 4 ≤ q * m ^ 2 := Nat.mul_le_mul_left q hm2
  have hmle : 2 * m ^ 2 ≤ q * m ^ 2 := Nat.mul_le_mul_right _ hq2
  refine ⟨by omega, q, m, hq, by omega, by omega, ?_⟩
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm

end Mo332255Subcases

#print axioms Mo332255Subcases.finite_range
#print axioms Mo332255Subcases.of_dvd
#print axioms Mo332255Subcases.of_dvd_four
#print axioms Mo332255Subcases.family
