import Mathlib.Tactic

/-!
# oeis-a242442.R1.H2.R2.H2 subcases (honestly non-progress)

Target H2: for every prime `p ≥ 29` and `s = 1` or `s = 5` there
are odd `u, v` and `w` with `w % 6 = s` and
`4 * (1 * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2`.

Proved here, independently:
* the finite range `29 ≤ p < 200` (37 primes, both values of `s`,
  74 witnesses), by an explicit witness table checked entry by
  entry with `norm_num` (no `native_decide`); table coverage is
  kernel `decide`;
* elementary consequences of the equation for odd `u`: `w` is odd,
  `w ^ 2 % 3 = p ^ 2 % 3`, and `w < 2 * p` when also `v` is odd
  (hence positive).

The general range of primes is untouched; explicitly non-progress.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease); handoff/review bodies not read or used;
nothing submitted upstream.
-/

namespace A242442Subcases

/-- Explicit witnesses `(p, s, u, v, w)` for every prime
`29 ≤ p < 200` and `s ∈ {1, 5}` (smallest such `w`, then smallest
odd `v`, in each case). -/
def witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (29, 1, 27, 7, 1), (29, 5, 19, 5, 41), (31, 1, 33, 3, 19), (31, 5, 25, 9, 5),
    (37, 1, 5, 15, 1), (37, 5, 21, 9, 47), (41, 1, 43, 7, 1), (41, 5, 21, 7, 65),
    (43, 1, 49, 1, 13), (43, 5, 25, 15, 11), (47, 1, 33, 15, 13), (47, 5, 25, 17, 5),
    (53, 1, 61, 1, 7), (53, 5, 43, 15, 17), (59, 1, 47, 17, 19), (59, 5, 57, 13, 11),
    (61, 1, 69, 5, 1), (61, 5, 51, 15, 41), (67, 1, 49, 21, 13), (67, 5, 73, 9, 5),
    (71, 1, 15, 25, 67), (71, 5, 73, 13, 11), (73, 1, 83, 5, 7), (73, 5, 59, 21, 17),
    (79, 1, 63, 23, 19), (79, 5, 89, 7, 5), (83, 1, 79, 19, 13), (83, 5, 33, 31, 35),
    (89, 1, 43, 33, 1), (89, 5, 99, 5, 41), (97, 1, 109, 9, 7), (97, 5, 69, 31, 17),
    (101, 1, 35, 39, 25), (101, 5, 115, 5, 23), (103, 1, 95, 25, 19), (103, 5, 103, 21, 5),
    (107, 1, 111, 19, 13), (107, 5, 105, 23, 5), (109, 1, 125, 5, 7), (109, 5, 101, 23, 65),
    (113, 1, 85, 35, 1), (113, 5, 123, 15, 17), (127, 1, 119, 29, 43), (127, 5, 145, 5, 29),
    (131, 1, 145, 15, 13), (131, 5, 151, 3, 5), (137, 1, 155, 5, 49), (137, 5, 123, 35, 17),
    (139, 1, 121, 33, 85), (139, 5, 153, 17, 11), (149, 1, 53, 57, 49), (149, 5, 115, 45, 23),
    (151, 1, 159, 25, 19), (151, 5, 135, 39, 5), (157, 1, 93, 55, 7), (157, 5, 181, 1, 17),
    (163, 1, 151, 39, 37), (163, 5, 87, 59, 5), (167, 1, 191, 9, 13), (167, 5, 169, 31, 53),
    (173, 1, 187, 15, 97), (173, 5, 179, 31, 23), (179, 1, 193, 23, 61), (179, 5, 201, 17, 5),
    (181, 1, 187, 33, 1), (181, 5, 165, 41, 95), (191, 1, 33, 77, 19), (191, 5, 111, 67, 35),
    (193, 1, 141, 61, 7), (193, 5, 221, 9, 23), (197, 1, 227, 5, 7), (197, 5, 203, 35, 47),
    (199, 1, 191, 45, 19), (199, 5, 169, 55, 11)
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every table entry really is a witness for its `(p, s)`. -/
theorem witnesses_properties :
    ∀ t ∈ witnesses, Odd t.2.2.1 ∧ Odd t.2.2.2.1 ∧
      t.2.2.2.2 % 6 = t.2.1 ∧
      4 * (1 * t.1 ^ 2) = 3 * t.2.2.1 ^ 2 + 24 * t.2.2.2.1 ^ 2 + t.2.2.2.2 ^ 2 := by
  intro t ht
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The table covers every prime `29 ≤ p < 200` and `s ∈ {1, 5}`. -/
theorem witnesses_cover :
    ∀ p ∈ List.range 200, p.Prime → 29 ≤ p → ∀ s ∈ [1, 5],
      witnesses.any (fun t => t.1 == p && t.2.1 == s) = true := by
  decide

/-- Finite range of H2: all primes `29 ≤ p < 200`. -/
theorem finite_range {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) (hp200 : p < 200)
    {s : ℕ} (hs : s = 1 ∨ s = 5) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w % 6 = s ∧
      4 * (1 * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2 := by
  have hmem : p ∈ List.range 200 := List.mem_range.mpr hp200
  have hsmem : s ∈ [1, 5] := by rcases hs with rfl | rfl <;> decide
  have hcov := witnesses_cover p hmem hp hp29 s hsmem
  rw [List.any_eq_true] at hcov
  obtain ⟨t, htmem, ht⟩ := hcov
  obtain ⟨a, b, u, v, w⟩ := t
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨h1, h2⟩ := ht
  rw [h1, h2] at htmem
  exact ⟨u, v, w, witnesses_properties (p, s, u, v, w) htmem⟩

/-- In any solution with `u` odd, `w` is odd. -/
theorem odd_w_of_odd_u {p u v w : ℕ} (hu : Odd u)
    (h : 4 * (1 * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2) : Odd w := by
  have hu2 : u ^ 2 % 2 = 1 := by
    rw [Nat.pow_mod, Nat.odd_iff.mp hu]
  have hmod : (4 * (1 * p ^ 2)) % 2 = (3 * u ^ 2 + 24 * v ^ 2 + w ^ 2) % 2 := by
    rw [h]
  have hw2 : w ^ 2 % 2 = 1 := by omega
  rw [Nat.pow_mod] at hw2
  rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h2 | h2
  · rw [h2] at hw2
    norm_num at hw2
  · rw [Nat.odd_iff]
    exact h2

/-- In any solution, `w ^ 2 ≡ p ^ 2 (mod 3)`. -/
theorem sq_mod_three {p u v w : ℕ}
    (h : 4 * (1 * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2) :
    w ^ 2 % 3 = p ^ 2 % 3 := by
  have hmod : (4 * (1 * p ^ 2)) % 3 = (3 * u ^ 2 + 24 * v ^ 2 + w ^ 2) % 3 := by
    rw [h]
  omega

/-- In any solution with `u, v` odd, `w < 2 * p`. -/
theorem w_lt_two_p {p u v w : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 4 * (1 * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2) : w < 2 * p := by
  have hu1 : 1 ≤ u := hu.pos
  have hv1 : 1 ≤ v := hv.pos
  by_contra hle
  have hle' : 2 * p ≤ w := Nat.le_of_not_lt hle
  nlinarith [sq_nonneg (w - 2 * p : ℤ), h, hu1, hv1, hle',
    Int.natCast_nonneg p, Int.natCast_nonneg u, Int.natCast_nonneg v,
    Int.natCast_nonneg w]

#print axioms finite_range
#print axioms odd_w_of_odd_u
#print axioms sq_mod_three
#print axioms w_lt_two_p
#print axioms witnesses_properties
#print axioms witnesses_cover

end A242442Subcases
