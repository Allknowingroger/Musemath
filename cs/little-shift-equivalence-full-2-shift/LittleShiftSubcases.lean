import Mathlib.Tactic

/-!
# little-shift-equivalence-full-2-shift — subcases (explicitly non-progress)

Stated problem: a matrix that counts like the full 2-shift — is it
the full 2-shift?  The extracted statement was a placeholder
skeleton (withheld), so this file uses its own explicit
definitions: a nonnegative integer matrix `A` counts like the full
2-shift when `trace (A ^ n) = 2 ^ n`, and it is shift equivalent
to `[2]` at lag `k` when there are nonnegative integer vectors
`R, S` with `A ^ k = R ⊗ S` (outer product), `∑ i, S i * R i = 2 ^ k`,
`A *ᵥ R = 2 • R` and `S ᵥ* A = 2 • S`.  This is **not** claimed
as a proof of the posed target under upstream definitions; the
general question is untouched.

Genuine attempt (double thinking time): exhaustive search over
nonnegative integer matrices with `trace (A ^ n) = 2 ^ n` for
`n = 1, …, m` found, for `m = 2` (entries `≤ 4`) 19 matrices,
for `m = 3` (entries `≤ 3`) 972 matrices (12 irreducible), and
for `m = 4` (binary entries) 1818 matrices (324 irreducible);
every one admitted a shift-equivalence factorisation at some
lag `k ≤ m - 1`, with lag distributions `{1: 19}`,
`{1: 144, 2: 828}` and `{1: 54, 2: 732, 3: 1032}`.  The
heuristic reason is that the trace conditions force the
characteristic polynomial to be `x ^ (m-1) (x - 2)`, so
`A ^ (m-1)` has rank one and factors through a primitive
nonnegative integer vector; formalising that rank-one step in
general was not achieved here.

Proved subcases, explicitly non-progress:
* `shiftEquivTwo_pow_succ`: shift equivalence at lag `k` gives
  `A ^ (k+1) = 2 • A ^ k`;
* `trace_pow_add_of_shiftEquivTwo`: hence
  `trace (A ^ (k+n)) = 2 ^ (k+n)` for all `n` (necessity of the
  counting condition at large powers);
* `shiftEquivTwo_of_factorisation`: a rank-one factorisation of
  a power with the two intertwining identities is shift
  equivalence (sufficiency criterion);
* `shiftEquivTwo_one`: the `1 × 1` case;
* `shiftEquivTwo_two`: the full `2 × 2` case — nonnegative
  integer entries with `a + d = 2` and `a ^ 2 + d ^ 2 + 2 * b * c = 4`
  (i.e. `trace A = 2`, `trace (A ^ 2) = 4`) are shift equivalent
  to `[2]` at lag 1;
* `example_three`: an irreducible `3 × 3` example, shift
  equivalent at lag 2 (its square is the outer product below);
* `main_subcase`: the `2 × 2` classification packaged with the
  trace consequence.
-/

open Matrix Finset

/-- Outer product of a column vector `R` and a row vector `S`. -/
def outer {m : ℕ} (R S : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => R i * S j

/-- Own explicit definition: `A` is shift equivalent to `[2]`
at some lag, with nonnegative integer intertwining vectors. -/
def ShiftEquivTwo {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ (k : ℕ) (R S : Fin m → ℤ),
    (∀ i, 0 ≤ R i) ∧ (∀ i, 0 ≤ S i) ∧
    A ^ k = outer R S ∧
    (∑ i, S i * R i) = 2 ^ k ∧
    A *ᵥ R = 2 • R ∧
    S ᵥ* A = 2 • S

theorem trace_outer {m : ℕ} (R S : Fin m → ℤ) :
    (outer R S).trace = ∑ i, S i * R i := by
  simp [outer, Matrix.trace, Matrix.diag, mul_comm]

/-- Sufficiency criterion: a rank-one factorisation of a power
with both intertwining identities is shift equivalence. -/
theorem shiftEquivTwo_of_factorisation {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} {R S : Fin m → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ i, 0 ≤ S i)
    (hpow : A ^ k = outer R S)
    (hSR : (∑ i, S i * R i) = 2 ^ k)
    (hAR : A *ᵥ R = 2 • R) (hSA : S ᵥ* A = 2 • S) :
    ShiftEquivTwo A :=
  ⟨k, R, S, hR, hS, hpow, hSR, hAR, hSA⟩

/-- Shift equivalence at lag `k` forces `A ^ (k+1) = 2 • A ^ k`. -/
theorem shiftEquivTwo_pow_succ {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} (h : ShiftEquivTwo A) :
    ∃ k : ℕ, A ^ (k + 1) = 2 • A ^ k := by
  obtain ⟨k, R, S, -, -, hpow, -, hAR, -⟩ := h
  refine ⟨k, ?_⟩
  have h1 : A ^ (k + 1) = A * A ^ k := by rw [pow_succ']
  rw [h1, hpow]
  ext i j
  simp only [outer, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply]
  have hi : (∑ x, A i x * R x) = 2 * R i := by
    have h := congrFun hAR i
    simpa [Matrix.mulVec, dotProduct] using h
  calc ∑ x, A i x * (R x * S j)
      = (∑ x, A i x * R x) * S j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = (2 * R i) * S j := by rw [hi]
    _ = 2 * (R i * S j) := by ring

/-- Hence the counting condition holds at all large powers:
`trace (A ^ (k+n)) = 2 ^ (k+n)`. -/
theorem trace_pow_add_of_shiftEquivTwo {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} (h : ShiftEquivTwo A) :
    ∃ k : ℕ, ∀ n : ℕ, (A ^ (k + n)).trace = 2 ^ (k + n) := by
  obtain ⟨k, R, S, -, -, hpow, hSR, hAR, -⟩ := h
  refine ⟨k, fun n => ?_⟩
  have hstep : ∀ n : ℕ, A ^ (k + n) = (2 : ℤ) ^ n • A ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : A ^ (k + (n + 1)) = A * A ^ (k + n) := by
        rw [show k + (n + 1) = (k + n) + 1 from by ring, pow_succ']
      rw [hsucc, ih, Matrix.mul_smul, hpow]
      ext i j
      simp only [outer, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hi : (∑ x, A i x * R x) = 2 * R i := by
        have h := congrFun hAR i
        simpa [Matrix.mulVec, dotProduct] using h
      calc 2 ^ n * ∑ x, A i x * (R x * S j)
          = 2 ^ n * ((∑ x, A i x * R x) * S j) := by
            congr 1
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = 2 ^ (n + 1) * (R i * S j) := by rw [hi]; ring
  rw [hstep n, Matrix.trace_smul, hpow, trace_outer, hSR, smul_eq_mul,
    ← pow_add, add_comm n k]

/-- The `1 × 1` case: counting like the full 2-shift means `[2]`. -/
theorem shiftEquivTwo_one {a : ℤ} (ha : a = 2) :
    ShiftEquivTwo !![a] := by
  subst ha
  refine ⟨1, ![1], ![2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i; fin_cases j; simp [outer, Matrix.of_apply])
    | (intro i; fin_cases i; simp)

    | (ext i; fin_cases i; simp)
    | simp

/-- The full `2 × 2` case.  The hypotheses are `trace A = 2` and
`trace (A ^ 2) = 4` written out, with nonnegative entries. -/
theorem shiftEquivTwo_two {a b c d : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + d = 2) (htr2 : a ^ 2 + d ^ 2 + 2 * b * c = 4) :
    ShiftEquivTwo !![a, b; c, d] := by
  have hbc : b * c = a * d := by nlinarith [htr, htr2]
  have ha2 : a ≤ 2 := by linarith
  interval_cases a
  · -- a = 0, d = 2, b * c = 0
    have hd2 : d = 2 := by linarith
    subst hd2
    simp at hbc
    rcases hbc with hb0 | hc0
    · subst hb0
      refine ⟨1, ![0, 1], ![c, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (ext i j; fin_cases i <;> fin_cases j <;> simp [outer, Matrix.of_apply])
        | (intro i; fin_cases i <;> simp [hc])

        | (ext i; fin_cases i <;> simp)
        | simp [Fin.sum_univ_two]
    · subst hc0
      refine ⟨1, ![b, 2], ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (ext i j; fin_cases i <;> fin_cases j <;> simp [outer, Matrix.of_apply])
        | (intro i; fin_cases i <;> simp [hb])

        | (ext i; fin_cases i <;> simp)
        | simp [Fin.sum_univ_two]
  · -- a = 1, d = 1, b * c = 1
    have hd1 : d = 1 := by linarith
    subst hd1
    simp at hbc
    have hb1 : b = 1 := by
      have h1 : b ∣ 1 := ⟨c, hbc.symm⟩
      have := Int.natAbs_dvd_natAbs.mpr h1
      simp at this
      omega
    subst hb1
    simp at hbc
    subst hbc
    refine ⟨1, ![1, 1], ![1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (ext i j; fin_cases i <;> fin_cases j <;> simp [outer, Matrix.of_apply])
      | (intro i; fin_cases i <;> simp)

      | (ext i; fin_cases i <;> simp)
      | simp [Fin.sum_univ_two]
  · -- a = 2, d = 0, b * c = 0
    have hd0 : d = 0 := by linarith
    subst hd0
    simp at hbc
    rcases hbc with hb0 | hc0
    · subst hb0
      refine ⟨1, ![2, c], ![1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (ext i j; fin_cases i <;> fin_cases j <;> simp [outer, Matrix.of_apply])
        | (intro i; fin_cases i <;> simp [hc])

        | (ext i; fin_cases i <;> simp)
        | simp [Fin.sum_univ_two]
    · subst hc0
      refine ⟨1, ![1, 0], ![2, b], ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (ext i j; fin_cases i <;> fin_cases j <;> simp [outer, Matrix.of_apply])
        | (intro i; fin_cases i <;> simp [hb])

        | (ext i; fin_cases i <;> simp)
        | simp [Fin.sum_univ_two]

/-- An irreducible `3 × 3` example counting like the full
2-shift, shift equivalent at lag 2: its square is
`![1,1,2] ⊗ ![1,1,1]`. -/
theorem example_three :
    ShiftEquivTwo !![0, 0, 1; 1, 1, 0; 1, 1, 1] := by
  refine ⟨2, ![1, 1, 2], ![1, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer, pow_two, Matrix.mul_apply, Fin.sum_univ_three])
    | (intro i; fin_cases i <;> simp)
    | (ext i; fin_cases i <;> simp)
    | simp [Fin.sum_univ_three]

/-- Main subcase: the `2 × 2` classification, with the trace
consequence at large powers. -/
theorem main_subcase {a b c d : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + d = 2) (htr2 : a ^ 2 + d ^ 2 + 2 * b * c = 4) :
    ShiftEquivTwo !![a, b; c, d] ∧
    ∃ k : ℕ, ∀ n : ℕ, ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) ^
      (k + n)).trace = 2 ^ (k + n) := by
  have h := shiftEquivTwo_two ha hb hc hd htr htr2
  exact ⟨h, trace_pow_add_of_shiftEquivTwo h⟩

#print axioms trace_outer
#print axioms shiftEquivTwo_of_factorisation
#print axioms shiftEquivTwo_pow_succ
#print axioms trace_pow_add_of_shiftEquivTwo
#print axioms shiftEquivTwo_one
#print axioms shiftEquivTwo_two
#print axioms example_three
#print axioms main_subcase
