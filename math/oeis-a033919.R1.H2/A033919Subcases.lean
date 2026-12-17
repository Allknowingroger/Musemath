import Mathlib.Tactic

/-!
# oeis-a033919.R1.H2 subcases (honestly non-progress)

Target H2: for every `k` with `k % 4 = 3` and `k < 78557` there is
`m` with `k + 2 ^ m` prime.

Proved here, independently:
* the finite range `k < 300` (75 values of `k`), by an explicit
  witness table; each primality is checked by `norm_num` prime
  certificates (no `native_decide`; plain kernel `decide` on the
  largest witness prime `536871199` ran out of memory, disclosed;
  range reduced from `k < 1000` after the 250-goal `norm_num`
  table check exceeded 8 minutes under CPU throttling, disclosed);
* elementary mod-4 observations: `m = 0` never works for `k > 3`
  (`4 ∣ k + 1`), `m = 1` gives `k + 2 ≡ 1 [MOD 4]`, and `m ≥ 2`
  gives `k + 2 ^ m ≡ 3 [MOD 4]`.

The full range `k < 78557` is untouched; explicitly non-progress.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 1 at lease); handoff/review bodies not read or used;
nothing submitted upstream.
-/

namespace A033919Subcases

/-- Explicit witnesses `(k, m)` with `k + 2 ^ m` prime, for every
`k < 300` with `k % 4 = 3` (smallest such `m` in each case). -/
def witnesses : List (ℕ × ℕ) :=
  [
    (3, 1), (7, 2), (11, 1), (15, 1), (19, 2), (23, 3), (27, 1), (31, 4), (35, 1), (39, 1),
    (43, 2), (47, 5), (51, 1), (55, 2), (59, 1), (63, 2), (67, 2), (71, 1), (75, 2), (79, 2),
    (83, 7), (87, 1), (91, 4), (95, 1), (99, 1), (103, 2), (107, 1), (111, 1), (115, 4), (119, 3),
    (123, 2), (127, 2), (131, 3), (135, 1), (139, 10), (143, 3), (147, 1), (151, 4), (155, 1),
    (159, 2), (163, 2), (167, 5), (171, 1), (175, 2), (179, 1), (183, 3), (187, 2), (191, 1),
    (195, 1), (199, 6), (203, 3), (207, 2), (211, 4), (215, 3), (219, 2), (223, 2), (227, 1),
    (231, 1), (235, 2), (239, 1), (243, 3), (247, 2), (251, 5), (255, 1), (259, 2), (263, 3),
    (267, 1), (271, 20), (275, 1), (279, 1), (283, 6), (287, 29), (291, 1), (295, 4), (299, 3)
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every table entry really is a witness for its `k`. -/
theorem witnesses_properties :
    ∀ t ∈ witnesses, (t.1 + 2 ^ t.2).Prime := by
  intro t ht
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The table covers every `k < 300` with `k % 4 = 3`. -/
theorem witnesses_cover :
    ∀ k ∈ List.range 300, k % 4 = 3 →
      witnesses.any (fun t => t.1 == k) = true := by
  decide

/-- Finite range of H2: all `k < 300` with `k % 4 = 3`. -/
theorem finite_range {k : ℕ} (hk : k % 4 = 3) (hk300 : k < 300) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  have hmem : k ∈ List.range 300 := List.mem_range.mpr hk300
  have hcov := witnesses_cover k hmem hk
  rw [List.any_eq_true] at hcov
  obtain ⟨t, htmem, ht⟩ := hcov
  obtain ⟨a, m⟩ := t
  simp only [beq_iff_eq] at ht
  rw [ht] at htmem
  exact ⟨m, witnesses_properties (k, m) htmem⟩

/-- `m = 0` never works for `k > 3` with `k % 4 = 3`: `4 ∣ k + 1`
and `k + 1 > 4`. -/
theorem not_prime_add_one {k : ℕ} (hk : k % 4 = 3) (hk3 : 3 < k) :
    ¬ (k + 2 ^ 0).Prime := by
  intro hp
  have hdvd : 4 ∣ k + 2 ^ 0 := by
    have : k + 2 ^ 0 = k + 1 := by norm_num
    rw [this]
    omega
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp 4 hdvd) with h | h <;> omega

/-- For `m ≥ 2`, `k + 2 ^ m ≡ 3 [MOD 4]` when `k % 4 = 3`. -/
theorem mod_four_of_two_le {k m : ℕ} (hk : k % 4 = 3) (hm : 2 ≤ m) :
    (k + 2 ^ m) % 4 = 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have h4 : 4 ∣ 2 ^ (j + 2) := ⟨2 ^ j, by rw [pow_add]; ring⟩
  omega

/-- For `m = 1`, `k + 2 ≡ 1 [MOD 4]` when `k % 4 = 3`. -/
theorem mod_four_one {k : ℕ} (hk : k % 4 = 3) :
    (k + 2 ^ 1) % 4 = 1 := by
  omega

#print axioms finite_range
#print axioms not_prime_add_one
#print axioms mod_four_of_two_le
#print axioms mod_four_one
#print axioms witnesses_properties
#print axioms witnesses_cover

end A033919Subcases
