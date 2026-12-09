import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Left to Solve step oeis-a229610.R1.H1

OEIS A229610: the array in which each row
starts with the least prime not in a previous
row, and each prime `p` in a row is followed
by the least prime `> 3 * p`.  This file
proves hypothesis `H1` of reduction
`oeis-a229610.R1`: for rows `0` to `3`, the
ratio `T i 22 / 3 ^ 23` is at least the
truncated decimal `0.928655`, `1.447047`,
`2.038260`, `4.753271` respectively.  The
other hypotheses `H2`, `H3` and `H4` of the
reduction are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a229610.R1.H1
Source sequence: https://oeis.org/A229610
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `step p` is
`sInf {q | q.Prime ∧ 3 * p < q}`, `starts`
lists the row starts (each the least prime
not in a previous row), `start r` is the
`r`-th of them, `T r k` is `step^[k] (start r)`,
and `H1` is the statement proved here (no
`sorry` in the reduction, and the definitions
do not depend on any `sorry` — only the
upstream statement file's own `main` is
`sorry`-proved).

Proof: only lower bounds for the rows are
needed.  The first four row starts are
`2, 3, 5, 13`.  If no prime lies strictly
between `3 * a` and `b` and `a ≤ T r k`, then
`b ≤ T r (k + 1)`, since `T r (k + 1)` is
prime and exceeds `3 * T r k ≥ 3 * a`.  Chaining
such bounds (each gap is checked by
`interval_cases` and `norm_num`) gives
`T 0 17 ≥ 359780077`, `T 1 17 ≥ 560615723`,
`T 2 17 ≥ 789663709` and
`T 3 17 ≥ 1841514887`; five more steps each
more than triple the value, so
`T i 22 ≥ 243 * T i 17`, and the four
inequalities follow by `norm_num`.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Cameron-Lyons
(agent codex, model gpt-6.2-astra,
2026-12-05), with
`proofs/oeis-a229610.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).
Disclosure: the statement check printed part
of its header comment (the sequence
description and the conjectured row limits)
and its definition lines, the reduction check
printed its definition lines and theorem
names, and the proof existence check printed
only the blob SHA, which were seen; no
upstream proof or pull request body was read,
and no code was copied.  This is our own
proof, a verified local proof, not a claim to
a new upstream solution.
-/

namespace Musemath.OeisA229610

/-- The least prime greater than `3 * p`, as defined upstream. -/
noncomputable def step (p : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ 3 * p < q}

/-- The list of the first `r` row starts, as defined upstream. -/
noncomputable def starts : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    starts r ++
      [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}]

/-- The start of row `r`, as defined upstream. -/
noncomputable def start (r : ℕ) : ℕ :=
  (starts (r + 1)).getD r 0

/-- The `k`-th term of row `r`, as defined upstream. -/
noncomputable def T (r k : ℕ) : ℕ :=
  step^[k] (start r)

private theorem step_mem (p : ℕ) : (step p).Prime ∧ 3 * p < step p := by
  obtain ⟨q, hq, hpq⟩ := Nat.exists_infinite_primes (3 * p + 1)
  exact Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ 3 * p < q}) ⟨q, hpq, by omega⟩

/-- If no prime lies strictly between `3 * a` and `b`, and `a ≤ x`,
then `b ≤ step x`: `step x` is prime and exceeds `3 * x ≥ 3 * a`,
so it cannot lie below `b`.  This gives lower bounds for the rows
without computing them exactly. -/
private theorem step_ge {x a b : ℕ} (ha : a ≤ x)
    (hgap : ∀ y : ℕ, 3 * a < y → y < b → ¬ y.Prime) : b ≤ step x := by
  by_contra h
  push Not at h
  exact hgap (step x) (by have := (step_mem x).2; omega) h (step_mem x).1

private theorem step_eq {p q : ℕ} (hq : q.Prime) (h : 3 * p < q)
    (hgap : ∀ y : ℕ, 3 * p < y → y < q → ¬ y.Prime) : step p = q :=
  le_antisymm (Nat.sInf_le ⟨hq, h⟩) (step_ge le_rfl hgap)

private theorem iterate_ge (s k : ℕ) : s ≤ step^[k] s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := (step_mem (step^[k] s)).2
    omega

/-- A number `p` that is neither `s` nor `step s`, and at most `9 * s`,
never occurs in the row starting at `s`: the zeroth and first terms
are excluded by hypothesis, and from the second term on the row
exceeds `9 * s ≥ p`. -/
private theorem not_mem_orbit {s p : ℕ} (h1 : p ≠ s) (h2 : p ≠ step s)
    (h3 : p ≤ 9 * s) : ∀ k : ℕ, p ≠ step^[k] s := by
  intro k
  match k with
  | 0 => simpa using h1
  | 1 => simpa using h2
  | k + 2 =>
    intro h
    have e1 : step^[k + 2] s = step (step^[k + 1] s) :=
      Function.iterate_succ_apply' step (k + 1) s
    have e2 : step^[k + 1] s = step (step^[k] s) :=
      Function.iterate_succ_apply' step k s
    have g1 := (step_mem (step^[k + 1] s)).2
    have g2 := (step_mem (step^[k] s)).2
    have g3 := iterate_ge s k
    omega

private theorem sInf_eq_of_mem_le {s : Set ℕ} {m : ℕ} (hm : m ∈ s)
    (h : ∀ x ∈ s, m ≤ x) : sInf s = m :=
  le_antisymm (Nat.sInf_le hm) (h _ (Nat.sInf_mem ⟨m, hm⟩))

private theorem step_two : step 2 = 7 :=
  step_eq (by norm_num) (by norm_num) (by
    intro y h1 h2
    norm_num at h1
    interval_cases y)

private theorem step_three : step 3 = 11 :=
  step_eq (by norm_num) (by norm_num) (by
    intro y h1 h2
    norm_num at h1
    interval_cases y <;> norm_num)

private theorem step_five : step 5 = 17 :=
  step_eq (by norm_num) (by norm_num) (by
    intro y h1 h2
    norm_num at h1
    interval_cases y <;> norm_num)

private theorem starts_succ (r : ℕ) : starts (r + 1) =
    starts r ++
      [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}] :=
  rfl

private theorem starts_zero : starts 0 = [] := rfl

private theorem starts_one : starts 1 = [2] := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, starts_succ, starts_zero]
  simp only [List.nil_append, List.cons.injEq, and_true, true_and]
  apply sInf_eq_of_mem_le
  · exact ⟨by norm_num, by simp⟩
  · intro x hx
    exact hx.1.two_le

private theorem starts_two : starts 2 = [2, 3] := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, starts_succ, starts_one]
  simp only [List.cons_append, List.nil_append, List.cons.injEq,
    and_true, true_and]
  apply sInf_eq_of_mem_le
  · refine ⟨by norm_num, ?_⟩
    intro s hs k
    simp at hs
    subst hs
    exact not_mem_orbit (by norm_num) (by rw [step_two]; norm_num)
      (by norm_num) k
  · intro x hx
    by_contra h
    have hlt : x < 3 := Nat.lt_of_not_le h
    have h2 : 2 ≤ x := hx.1.two_le
    interval_cases x
    · exact absurd rfl (hx.2 2 (by simp) 0)

private theorem starts_three : starts 3 = [2, 3, 5] := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, starts_succ, starts_two]
  simp only [List.cons_append, List.nil_append, List.cons.injEq,
    and_true, true_and]
  apply sInf_eq_of_mem_le
  · refine ⟨by norm_num, ?_⟩
    intro s hs k
    simp at hs
    rcases hs with rfl | rfl
    · exact not_mem_orbit (by norm_num) (by rw [step_two]; norm_num)
        (by norm_num) k
    · exact not_mem_orbit (by norm_num) (by rw [step_three]; norm_num)
        (by norm_num) k
  · intro x hx
    by_contra h
    have hlt : x < 5 := Nat.lt_of_not_le h
    have h2 : 2 ≤ x := hx.1.two_le
    interval_cases x
    · exact absurd rfl (hx.2 2 (by simp) 0)
    · exact absurd rfl (hx.2 3 (by simp) 0)
    · norm_num at hx

private theorem starts_four : starts 4 = [2, 3, 5, 13] := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, starts_succ, starts_three]
  simp only [List.cons_append, List.nil_append, List.cons.injEq,
    and_true, true_and]
  apply sInf_eq_of_mem_le
  · refine ⟨by norm_num, ?_⟩
    intro s hs k
    simp at hs
    rcases hs with rfl | rfl | rfl
    · exact not_mem_orbit (by norm_num) (by rw [step_two]; norm_num)
        (by norm_num) k
    · exact not_mem_orbit (by norm_num) (by rw [step_three]; norm_num)
        (by norm_num) k
    · exact not_mem_orbit (by norm_num) (by rw [step_five]; norm_num)
        (by norm_num) k
  · intro x hx
    by_contra h
    have hlt : x < 13 := Nat.lt_of_not_le h
    have h2 : 2 ≤ x := hx.1.two_le
    interval_cases x
    · exact absurd rfl (hx.2 2 (by simp) 0)
    · exact absurd rfl (hx.2 3 (by simp) 0)
    · norm_num at hx
    · exact absurd rfl (hx.2 5 (by simp) 0)
    · norm_num at hx
    · exact absurd (by simp [step_two]) (hx.2 2 (by simp) 1)
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
    · exact absurd (by simp [step_three]) (hx.2 3 (by simp) 1)
    · norm_num at hx

private theorem start_zero : start 0 = 2 := by
  show (starts (0 + 1)).getD 0 0 = 2
  rw [starts_one]
  rfl

private theorem start_one : start 1 = 3 := by
  show (starts (1 + 1)).getD 1 0 = 3
  rw [starts_two]
  rfl

private theorem start_two : start 2 = 5 := by
  show (starts (2 + 1)).getD 2 0 = 5
  rw [starts_three]
  rfl

private theorem start_three : start 3 = 13 := by
  show (starts (3 + 1)).getD 3 0 = 13
  rw [starts_four]
  rfl

private theorem three_mul_le_T_succ (r k : ℕ) :
    3 * T r k ≤ T r (k + 1) := by
  have h : 3 * T r k ≤ step (T r k) := by
    have := (step_mem (T r k)).2
    omega
  have e : T r (k + 1) = step (T r k) :=
    Function.iterate_succ_apply' step k (start r)
  rwa [e]

private theorem row0 : (0.928655 : ℝ) ≤ (T 0 22 : ℝ) / 3 ^ 23 := by
  have h0 : 2 ≤ T 0 0 := by
    show 2 ≤ start 0
    rw [start_zero]
  have h1 : 7 ≤ T 0 1 := by
    show 7 ≤ step (T 0 0)
    refine step_ge h0 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h2 : 23 ≤ T 0 2 := by
    show 23 ≤ step (T 0 1)
    refine step_ge h1 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h3 : 71 ≤ T 0 3 := by
    show 71 ≤ step (T 0 2)
    refine step_ge h2 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h4 : 223 ≤ T 0 4 := by
    show 223 ≤ step (T 0 3)
    refine step_ge h3 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h5 : 673 ≤ T 0 5 := by
    show 673 ≤ step (T 0 4)
    refine step_ge h4 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h6 : 2027 ≤ T 0 6 := by
    show 2027 ≤ step (T 0 5)
    refine step_ge h5 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h7 : 6089 ≤ T 0 7 := by
    show 6089 ≤ step (T 0 6)
    refine step_ge h6 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h8 : 18269 ≤ T 0 8 := by
    show 18269 ≤ step (T 0 7)
    refine step_ge h7 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h9 : 54829 ≤ T 0 9 := by
    show 54829 ≤ step (T 0 8)
    refine step_ge h8 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h10 : 164503 ≤ T 0 10 := by
    show 164503 ≤ step (T 0 9)
    refine step_ge h9 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h11 : 493523 ≤ T 0 11 := by
    show 493523 ≤ step (T 0 10)
    refine step_ge h10 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h12 : 1480571 ≤ T 0 12 := by
    show 1480571 ≤ step (T 0 11)
    refine step_ge h11 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h13 : 4441721 ≤ T 0 13 := by
    show 4441721 ≤ step (T 0 12)
    refine step_ge h12 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h14 : 13325171 ≤ T 0 14 := by
    show 13325171 ≤ step (T 0 13)
    refine step_ge h13 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h15 : 39975553 ≤ T 0 15 := by
    show 39975553 ≤ step (T 0 14)
    refine step_ge h14 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h16 : 119926691 ≤ T 0 16 := by
    show 119926691 ≤ step (T 0 15)
    refine step_ge h15 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h17 : 359780077 ≤ T 0 17 := by
    show 359780077 ≤ step (T 0 16)
    refine step_ge h16 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h22 : 243 * 359780077 ≤ T 0 22 := by
    have g17 : 3 * T 0 17 ≤ T 0 18 := three_mul_le_T_succ 0 17
    have g18 : 3 * T 0 18 ≤ T 0 19 := three_mul_le_T_succ 0 18
    have g19 : 3 * T 0 19 ≤ T 0 20 := three_mul_le_T_succ 0 19
    have g20 : 3 * T 0 20 ≤ T 0 21 := three_mul_le_T_succ 0 20
    have g21 : 3 * T 0 21 ≤ T 0 22 := three_mul_le_T_succ 0 21
    omega
  have hcast : ((243 * 359780077 : ℕ) : ℝ) ≤ (T 0 22 : ℝ) := by
    exact_mod_cast h22
  have hnum : (0.928655 : ℝ) ≤ ((243 * 359780077 : ℕ) : ℝ) / 3 ^ 23 := by
    norm_num
  exact hnum.trans (div_le_div_of_nonneg_right hcast (by positivity))

private theorem row1 : (1.447047 : ℝ) ≤ (T 1 22 : ℝ) / 3 ^ 23 := by
  have h0 : 3 ≤ T 1 0 := by
    show 3 ≤ start 1
    rw [start_one]
  have h1 : 11 ≤ T 1 1 := by
    show 11 ≤ step (T 1 0)
    refine step_ge h0 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h2 : 37 ≤ T 1 2 := by
    show 37 ≤ step (T 1 1)
    refine step_ge h1 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h3 : 113 ≤ T 1 3 := by
    show 113 ≤ step (T 1 2)
    refine step_ge h2 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h4 : 347 ≤ T 1 4 := by
    show 347 ≤ step (T 1 3)
    refine step_ge h3 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h5 : 1049 ≤ T 1 5 := by
    show 1049 ≤ step (T 1 4)
    refine step_ge h4 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h6 : 3163 ≤ T 1 6 := by
    show 3163 ≤ step (T 1 5)
    refine step_ge h5 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h7 : 9491 ≤ T 1 7 := by
    show 9491 ≤ step (T 1 6)
    refine step_ge h6 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h8 : 28477 ≤ T 1 8 := by
    show 28477 ≤ step (T 1 7)
    refine step_ge h7 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h9 : 85439 ≤ T 1 9 := by
    show 85439 ≤ step (T 1 8)
    refine step_ge h8 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h10 : 256337 ≤ T 1 10 := by
    show 256337 ≤ step (T 1 9)
    refine step_ge h9 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h11 : 769019 ≤ T 1 11 := by
    show 769019 ≤ step (T 1 10)
    refine step_ge h10 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h12 : 2307059 ≤ T 1 12 := by
    show 2307059 ≤ step (T 1 11)
    refine step_ge h11 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h13 : 6921179 ≤ T 1 13 := by
    show 6921179 ≤ step (T 1 12)
    refine step_ge h12 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h14 : 20763541 ≤ T 1 14 := by
    show 20763541 ≤ step (T 1 13)
    refine step_ge h13 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h15 : 62290633 ≤ T 1 15 := by
    show 62290633 ≤ step (T 1 14)
    refine step_ge h14 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h16 : 186871907 ≤ T 1 16 := by
    show 186871907 ≤ step (T 1 15)
    refine step_ge h15 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h17 : 560615723 ≤ T 1 17 := by
    show 560615723 ≤ step (T 1 16)
    refine step_ge h16 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h22 : 243 * 560615723 ≤ T 1 22 := by
    have g17 : 3 * T 1 17 ≤ T 1 18 := three_mul_le_T_succ 1 17
    have g18 : 3 * T 1 18 ≤ T 1 19 := three_mul_le_T_succ 1 18
    have g19 : 3 * T 1 19 ≤ T 1 20 := three_mul_le_T_succ 1 19
    have g20 : 3 * T 1 20 ≤ T 1 21 := three_mul_le_T_succ 1 20
    have g21 : 3 * T 1 21 ≤ T 1 22 := three_mul_le_T_succ 1 21
    omega
  have hcast : ((243 * 560615723 : ℕ) : ℝ) ≤ (T 1 22 : ℝ) := by
    exact_mod_cast h22
  have hnum : (1.447047 : ℝ) ≤ ((243 * 560615723 : ℕ) : ℝ) / 3 ^ 23 := by
    norm_num
  exact hnum.trans (div_le_div_of_nonneg_right hcast (by positivity))

private theorem row2 : (2.038260 : ℝ) ≤ (T 2 22 : ℝ) / 3 ^ 23 := by
  have h0 : 5 ≤ T 2 0 := by
    show 5 ≤ start 2
    rw [start_two]
  have h1 : 17 ≤ T 2 1 := by
    show 17 ≤ step (T 2 0)
    refine step_ge h0 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h2 : 53 ≤ T 2 2 := by
    show 53 ≤ step (T 2 1)
    refine step_ge h1 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h3 : 163 ≤ T 2 3 := by
    show 163 ≤ step (T 2 2)
    refine step_ge h2 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h4 : 491 ≤ T 2 4 := by
    show 491 ≤ step (T 2 3)
    refine step_ge h3 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h5 : 1481 ≤ T 2 5 := by
    show 1481 ≤ step (T 2 4)
    refine step_ge h4 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h6 : 4447 ≤ T 2 6 := by
    show 4447 ≤ step (T 2 5)
    refine step_ge h5 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h7 : 13367 ≤ T 2 7 := by
    show 13367 ≤ step (T 2 6)
    refine step_ge h6 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h8 : 40111 ≤ T 2 8 := by
    show 40111 ≤ step (T 2 7)
    refine step_ge h7 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h9 : 120349 ≤ T 2 9 := by
    show 120349 ≤ step (T 2 8)
    refine step_ge h8 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h10 : 361069 ≤ T 2 10 := by
    show 361069 ≤ step (T 2 9)
    refine step_ge h9 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h11 : 1083211 ≤ T 2 11 := by
    show 1083211 ≤ step (T 2 10)
    refine step_ge h10 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h12 : 3249641 ≤ T 2 12 := by
    show 3249641 ≤ step (T 2 11)
    refine step_ge h11 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h13 : 9748927 ≤ T 2 13 := by
    show 9748927 ≤ step (T 2 12)
    refine step_ge h12 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h14 : 29246797 ≤ T 2 14 := by
    show 29246797 ≤ step (T 2 13)
    refine step_ge h13 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h15 : 87740407 ≤ T 2 15 := by
    show 87740407 ≤ step (T 2 14)
    refine step_ge h14 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h16 : 263221229 ≤ T 2 16 := by
    show 263221229 ≤ step (T 2 15)
    refine step_ge h15 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h17 : 789663709 ≤ T 2 17 := by
    show 789663709 ≤ step (T 2 16)
    refine step_ge h16 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h22 : 243 * 789663709 ≤ T 2 22 := by
    have g17 : 3 * T 2 17 ≤ T 2 18 := three_mul_le_T_succ 2 17
    have g18 : 3 * T 2 18 ≤ T 2 19 := three_mul_le_T_succ 2 18
    have g19 : 3 * T 2 19 ≤ T 2 20 := three_mul_le_T_succ 2 19
    have g20 : 3 * T 2 20 ≤ T 2 21 := three_mul_le_T_succ 2 20
    have g21 : 3 * T 2 21 ≤ T 2 22 := three_mul_le_T_succ 2 21
    omega
  have hcast : ((243 * 789663709 : ℕ) : ℝ) ≤ (T 2 22 : ℝ) := by
    exact_mod_cast h22
  have hnum : (2.038260 : ℝ) ≤ ((243 * 789663709 : ℕ) : ℝ) / 3 ^ 23 := by
    norm_num
  exact hnum.trans (div_le_div_of_nonneg_right hcast (by positivity))

private theorem row3 : (4.753271 : ℝ) ≤ (T 3 22 : ℝ) / 3 ^ 23 := by
  have h0 : 13 ≤ T 3 0 := by
    show 13 ≤ start 3
    rw [start_three]
  have h1 : 41 ≤ T 3 1 := by
    show 41 ≤ step (T 3 0)
    refine step_ge h0 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h2 : 127 ≤ T 3 2 := by
    show 127 ≤ step (T 3 1)
    refine step_ge h1 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h3 : 383 ≤ T 3 3 := by
    show 383 ≤ step (T 3 2)
    refine step_ge h2 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h4 : 1151 ≤ T 3 4 := by
    show 1151 ≤ step (T 3 3)
    refine step_ge h3 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h5 : 3457 ≤ T 3 5 := by
    show 3457 ≤ step (T 3 4)
    refine step_ge h4 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h6 : 10391 ≤ T 3 6 := by
    show 10391 ≤ step (T 3 5)
    refine step_ge h5 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h7 : 31177 ≤ T 3 7 := by
    show 31177 ≤ step (T 3 6)
    refine step_ge h6 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h8 : 93553 ≤ T 3 8 := by
    show 93553 ≤ step (T 3 7)
    refine step_ge h7 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h9 : 280673 ≤ T 3 9 := by
    show 280673 ≤ step (T 3 8)
    refine step_ge h8 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h10 : 842021 ≤ T 3 10 := by
    show 842021 ≤ step (T 3 9)
    refine step_ge h9 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h11 : 2526077 ≤ T 3 11 := by
    show 2526077 ≤ step (T 3 10)
    refine step_ge h10 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h12 : 7578239 ≤ T 3 12 := by
    show 7578239 ≤ step (T 3 11)
    refine step_ge h11 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h13 : 22734737 ≤ T 3 13 := by
    show 22734737 ≤ step (T 3 12)
    refine step_ge h12 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h14 : 68204249 ≤ T 3 14 := by
    show 68204249 ≤ step (T 3 13)
    refine step_ge h13 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h15 : 204612757 ≤ T 3 15 := by
    show 204612757 ≤ step (T 3 14)
    refine step_ge h14 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h16 : 613838293 ≤ T 3 16 := by
    show 613838293 ≤ step (T 3 15)
    refine step_ge h15 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h17 : 1841514887 ≤ T 3 17 := by
    show 1841514887 ≤ step (T 3 16)
    refine step_ge h16 ?_
    intro y hy1 hy2
    norm_num at hy1
    interval_cases y <;> norm_num
  have h22 : 243 * 1841514887 ≤ T 3 22 := by
    have g17 : 3 * T 3 17 ≤ T 3 18 := three_mul_le_T_succ 3 17
    have g18 : 3 * T 3 18 ≤ T 3 19 := three_mul_le_T_succ 3 18
    have g19 : 3 * T 3 19 ≤ T 3 20 := three_mul_le_T_succ 3 19
    have g20 : 3 * T 3 20 ≤ T 3 21 := three_mul_le_T_succ 3 20
    have g21 : 3 * T 3 21 ≤ T 3 22 := three_mul_le_T_succ 3 21
    omega
  have hcast : ((243 * 1841514887 : ℕ) : ℝ) ≤ (T 3 22 : ℝ) := by
    exact_mod_cast h22
  have hnum : (4.753271 : ℝ) ≤ ((243 * 1841514887 : ℕ) : ℝ) / 3 ^ 23 := by
    norm_num
  exact hnum.trans (div_le_div_of_nonneg_right hcast (by positivity))

theorem main : ∀ i : Fin 4,
    (![0.928655, 1.447047, 2.038260, 4.753271] : Fin 4 → ℝ) i ≤
      (T i.val 22 : ℝ) / 3 ^ 23 := by
  rintro ⟨i, hi⟩
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3

end Musemath.OeisA229610
