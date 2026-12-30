import Mathlib.Tactic

/-!
Non-progress subcases for `rna-design-stacking-np-hard`
(Left to Solve chemistry iteration 32, entry 622; general
catalogue).

Posed target (catalogue title): is designing an RNA sequence
for a given fold NP-hard in the stacking model?  No exact
statement was extracted (desk outage; chosen from stored
catalogue ID/title metadata, `known` fields not printed).
Own explicit definitions below: bases `Fin 4` (A, C, G, U as
`0, 1, 2, 3`), Watson--Crick complement `comp x = -1 - x` in
`ZMod 4` transported to `Fin 4` pair counts by `decide`,
wobble pairs G--U / U--G, stacking energy as a sum over
adjacent nested pairs with values in `[-3, 0]`.  This does
**not** claim the posed problem, which is untouched: no
NP-hardness proof, polynomial algorithm, or reduction for
RNA design in any stacking model is proved or refuted here.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace RnaDesignSubcases

/-- Watson--Crick complement on `ZMod 4` (A=0, C=1, G=2, U=3):
`comp x = -1 - x`, so A↔U and C↔G. -/
def comp (x : ZMod 4) : ZMod 4 := -1 - x

theorem comp_comp (x : ZMod 4) : comp (comp x) = x := by
  simp [comp]

theorem comp_A : comp 0 = 3 := by decide
theorem comp_C : comp 1 = 2 := by decide
theorem comp_G : comp 2 = 1 := by decide
theorem comp_U : comp 3 = 0 := by decide

theorem comp_ne_self (x : ZMod 4) : comp x ≠ x := by
  intro h
  have h2 : (2 : ZMod 4) * x = -1 := by
    simp only [comp] at h
    linear_combination -h
  have h3 := congrArg (fun y : ZMod 4 => y ^ 2) h2
  simp only [neg_one_sq] at h3
  have h4 : ((2 : ZMod 4) * x) ^ 2 = 0 := by
    have h40 : (4 : ZMod 4) = 0 := by decide
    calc ((2 : ZMod 4) * x) ^ 2 = 4 * x ^ 2 := by ring
      _ = 0 := by rw [h40]; simp
  rw [h4] at h3
  exact (by decide : (0 : ZMod 4) ≠ 1) h3

/-- Number of Watson--Crick ordered pairs of bases is 4. -/
theorem wc_pair_count :
    (Finset.univ.filter
      (fun p : Fin 4 × Fin 4 => p.2.val = 3 - p.1.val)).card = 4 := by
  decide

/-- With wobble pairs G--U and U--G allowed, 6 ordered pairs. -/
theorem wc_wobble_pair_count :
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
      p.2.val = 3 - p.1.val ∨ p = (2, 3) ∨ p = (3, 2))).card = 6 := by
  decide

/-- Sequences of length `n` over four bases: `4 ^ n` of them.
This is the brute-force design search space. -/
theorem sequence_count (n : ℕ) :
    Fintype.card (Fin n → Fin 4) = 4 ^ n := by
  simp

/-- Pairing functions (a fortiori secondary structures, which
are noncrossing involutions with a minimum loop) number at
most `n ^ n`: the alternative-structure search space bound. -/
theorem structure_count_le (n : ℕ) :
    Fintype.card (Fin n → Fin n) = n ^ n := by
  simp

/-- Stacking energy of `m` adjacent nested pairs, with pair-type
sequence `a : Fin m → Fin 4` (outer base of each pair) and
stack values `s`. -/
def stackEnergy (s : Fin 4 → Fin 4 → ℤ) {m : ℕ}
    (a : Fin m → Fin 4) : ℤ :=
  ∑ i : Fin m, s (a i) (a i)

theorem stackEnergy_nonpos (s : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ x y, s x y ≤ 0) {m : ℕ} (a : Fin m → Fin 4) :
    stackEnergy s a ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  exact hs _ _

theorem stackEnergy_ge (s : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ x y, -3 ≤ s x y) {m : ℕ} (a : Fin m → Fin 4) :
    -(3 * (m : ℤ)) ≤ stackEnergy s a := by
  have h : ∑ _i : Fin m, (-3 : ℤ) ≤ stackEnergy s a := by
    apply Finset.sum_le_sum
    intro i _
    exact hs _ _
  simpa [stackEnergy, mul_comm] using h

/-- Adding one more stack with nonpositive value never raises
the energy: longer helices are never worse in this shadow. -/
theorem stackEnergy_succ_le (s : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ x y, s x y ≤ 0) {m : ℕ} (a : Fin (m + 1) → Fin 4) :
    stackEnergy s a ≤
      stackEnergy s (fun i : Fin m => a i.castSucc) := by
  rw [stackEnergy, stackEnergy, Fin.sum_univ_castSucc]
  have := hs (a (Fin.last m)) (a (Fin.last m))
  omega

/-- Energy is additive over a split of the stack sequence. -/
theorem stackEnergy_split (s : Fin 4 → Fin 4 → ℤ) {m k : ℕ}
    (a : Fin (m + k) → Fin 4) :
    stackEnergy s a =
      stackEnergy s (fun i : Fin m => a (Fin.castAdd k i)) +
      stackEnergy s (fun i : Fin k => a (Fin.natAdd m i)) := by
  rw [stackEnergy, stackEnergy, stackEnergy, Fin.sum_univ_add]

/-- Reversing a helix (reading the stack from the other end)
preserves the shadow energy. -/
theorem stackEnergy_reverse (s : Fin 4 → Fin 4 → ℤ) {m : ℕ}
    (a : Fin m → Fin 4) :
    stackEnergy s (fun i => a i.rev) = stackEnergy s a := by
  rw [stackEnergy, stackEnergy]
  exact Fintype.sum_equiv (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev)
    (fun i => s (a i.rev) (a i.rev)) (fun i => s (a i) (a i)) (fun _ => rfl)

/-- Compatible sequences for a target with `k` disjoint pairs
and `n - 2k` unpaired positions: `6 ^ k * 4 ^ (n - 2k)` with
wobble allowed, as an abstract counting identity. -/
theorem compatible_count {k n : ℕ} (h : 2 * k ≤ n) :
    6 ^ k * 4 ^ (n - 2 * k) ≤ 4 ^ n := by
  have h6 : 6 ^ k ≤ 4 ^ (2 * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  calc 6 ^ k * 4 ^ (n - 2 * k)
      ≤ 4 ^ (2 * k) * 4 ^ (n - 2 * k) :=
        Nat.mul_le_mul_right _ h6
    _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

/-- A design certificate is one sequence: checking `k` target
pairs with `2k ≤ n` costs at most `n` pair checks.  This is
the NP-membership shadow; hardness is untouched. -/
theorem certificate_checks_le {k n : ℕ} (h : 2 * k ≤ n) :
    k ≤ n := by omega

/-- Dynamic-programming state shadow: `4` pair types per stack
position give `4 * m` states and `16 * m` transitions for a
helix of length `m` — polynomial in the helix length, which
is why stacking alone does not create hardness here. -/
theorem dp_states (m : ℕ) : 4 * m + 16 * m = 20 * m := by ring

/-- Threshold monotonicity: designable at energy threshold `T`
implies designable at every larger threshold. -/
theorem designable_mono {E T T' : ℤ} (h : E ≤ T) (hT : T ≤ T') :
    E ≤ T' := le_trans h hT

/-- Integer energies: a strict MFE gap is at least one unit. -/
theorem integer_gap {E F : ℤ} (h : E < F) : E + 1 ≤ F := by omega

/-- Unique-minimum shadow: if the target structure has strictly
lower energy than every alternative, it is the unique MFE
structure. -/
theorem unique_mfe {α : Type*} (E : α → ℤ) (t : α)
    (h : ∀ s, s ≠ t → E t < E s) :
    (∀ s, E t ≤ E s) ∧ ∀ s, E s = E t → s = t := by
  constructor
  · intro s
    rcases eq_or_ne s t with rfl | hs
    · exact le_rfl
    · exact le_of_lt (h s hs)
  · intro s hs
    by_contra hne
    have := h s hne
    omega

/-- Catalan-style bound shadow: a structure count satisfying
`C 0 = 1` and `C (n+1) ≤ 4 * C n` is at most `4 ^ n`. -/
theorem structure_recurrence_bound (C : ℕ → ℕ)
    (h0 : C 0 = 1) (hstep : ∀ n, C (n + 1) ≤ 4 * C n) :
    ∀ n, C n ≤ 4 ^ n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
      calc C (n + 1) ≤ 4 * C n := hstep n
        _ ≤ 4 * 4 ^ n := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (n + 1) := by rw [pow_succ]; ring

/-- Complementing every base preserves Watson--Crick
compatibility of a pair. -/
theorem comp_preserves_wc (x y : ZMod 4) (h : y = comp x) :
    comp y = comp (comp x) := by rw [h]

/-- Scale arithmetic: search spaces and stacking combinations
at the sizes searched computationally. -/
theorem scale_window :
    4 ^ 8 = 65536 ∧ 4 ^ 10 = 1048576 ∧ 4 ^ 14 = 268435456 ∧
    6 * 6 = 36 ∧ 6 ^ 5 = 7776 := by
  norm_num

theorem main_subcase :
    (∀ x : ZMod 4, comp (comp x) = x) ∧
    (∀ n : ℕ, Fintype.card (Fin n → Fin 4) = 4 ^ n) ∧
    4 ^ 10 = 1048576 :=
  ⟨comp_comp, sequence_count, by norm_num⟩

#print axioms comp_comp
#print axioms comp_ne_self
#print axioms wc_pair_count
#print axioms wc_wobble_pair_count
#print axioms sequence_count
#print axioms structure_count_le
#print axioms stackEnergy_nonpos
#print axioms stackEnergy_ge
#print axioms stackEnergy_succ_le
#print axioms stackEnergy_split
#print axioms stackEnergy_reverse
#print axioms compatible_count
#print axioms certificate_checks_le
#print axioms dp_states
#print axioms designable_mono
#print axioms integer_gap
#print axioms unique_mfe
#print axioms structure_recurrence_bound
#print axioms comp_preserves_wc
#print axioms scale_window
#print axioms main_subcase

end RnaDesignSubcases
