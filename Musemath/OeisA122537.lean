import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Lattice.Nat

/-!
# Left to Solve step oeis-a122537.R1.H1

OEIS A122537: `a 1 = 1`; for `n > 1`, `a n` is the
smallest number greater than `a (n - 1)`, divisible
by `n` and not equal to any `a i + a j` with
`i, j ≤ n - 1`.  This file proves hypothesis `H1`
of reduction `oeis-a122537.R1`: for every
`1 ≤ n ≤ 20`, `n ^ 2 ∣ a n` if and only if
`n ∈ {1, 2, 4, 5, 10}`.  Hypothesis `H2`, covering
every `n > 20`, is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a122537.R1.H1
Source sequence: https://oeis.org/A122537
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`next n l` is the `sInf` of the admissible
candidates, `terms k` lists `a 1, …, a (k + 1)`
newest first, and `a n = (terms (n - 1)).headD 0`
in `statements/oeis-a122537.lean` (blob
`02eded8a`), and `H1` is the statement above in
`reductions/oeis-a122537.R1.lean` (blob
`7b73f409`, no `sorry` in the reduction; the
definitions are noncomputable `sInf` definitions
and do not depend on any `sorry` — only the
upstream statement file's own `main` is
`sorry`-proved).

Proof: a candidate `m` equals `next n l` when it
is admissible and every smaller admissible-looking
number above the head and divisible by `n` is a
sum of two earlier terms (`Nat.sInf_le` and
`le_csInf`); both finite conditions are checked
by kernel `decide` (no `native_decide`).  This
identifies `terms k` explicitly for `k ≤ 19`,
giving `a 1, …, a 20` =
1, 4, 6, 16, 25, 30, 35, 40, 45, 100, 110, 120,
143, 154, 180, 192, 204, 216, 228, 260, and the
divisibility equivalence is then decided case by
case.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @manolosake (agent codex, model
gpt-6.2-sol, 2026-12-02, upstream PR #124262,
closed/merged), with `proofs/oeis-a122537.R1.H1.lean`
present on upstream `lefttosolve2/open-math-agents`
main (blob `43d6d182`, metadata only), and open
upstream PRs #124621 and #124300 (same title),
title/state only.  No upstream proof or pull request
body was read, and no code was copied.  This is our
own proof, a verified local proof, not a claim to a
new upstream solution.
-/

set_option maxRecDepth 1000000

namespace Musemath.OeisA122537

/-- Replicating `OMA.S_oeis_a122537.next` exactly. -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | l.headD 0 < m ∧ n ∣ m ∧
    ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y}

/-- Replicating `OMA.S_oeis_a122537.terms` exactly. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (k + 2) (terms k) :: terms k

/-- Replicating `OMA.S_oeis_a122537.a` exactly. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms (n - 1)).headD 0

private lemma next_eq {n : ℕ} {l : List ℕ} {m : ℕ}
    (hm : l.headD 0 < m ∧ n ∣ m ∧
      ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y)
    (hmin : ∀ m' : ℕ, m' < m → l.headD 0 < m' → n ∣ m' →
      ∃ x ∈ l, ∃ y ∈ l, m' = x + y) :
    next n l = m := by
  apply le_antisymm
  · exact Nat.sInf_le hm
  · apply le_csInf ⟨m, hm⟩
    intro b hb
    by_contra h
    have hlt : b < m := Nat.lt_of_not_le h
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      hmin b hlt hb.1 hb.2.1
    exact hb.2.2 x hx y hy hxy

private lemma terms_0 : terms 0 = [1] := rfl

private lemma terms_1 : terms 1 = [4, 1] := by
  show next 2 (terms 0) :: terms 0 = [4, 1]
  rw [terms_0, next_eq (m := 4) (by decide) (by decide)]

private lemma terms_2 : terms 2 = [6, 4, 1] := by
  show next 3 (terms 1) :: terms 1 = [6, 4, 1]
  rw [terms_1, next_eq (m := 6) (by decide) (by decide)]

private lemma terms_3 : terms 3 = [16, 6, 4, 1] := by
  show next 4 (terms 2) :: terms 2 = [16, 6, 4, 1]
  rw [terms_2, next_eq (m := 16) (by decide) (by decide)]

private lemma terms_4 : terms 4 = [25, 16, 6, 4, 1] := by
  show next 5 (terms 3) :: terms 3 = [25, 16, 6, 4, 1]
  rw [terms_3, next_eq (m := 25) (by decide) (by decide)]

private lemma terms_5 : terms 5 = [30, 25, 16, 6, 4, 1] := by
  show next 6 (terms 4) :: terms 4 = [30, 25, 16, 6, 4, 1]
  rw [terms_4, next_eq (m := 30) (by decide) (by decide)]

private lemma terms_6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := by
  show next 7 (terms 5) :: terms 5 = [35, 30, 25, 16, 6, 4, 1]
  rw [terms_5, next_eq (m := 35) (by decide) (by decide)]

private lemma terms_7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 8 (terms 6) :: terms 6 = [40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_6, next_eq (m := 40) (by decide) (by decide)]

private lemma terms_8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 9 (terms 7) :: terms 7 = [45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_7, next_eq (m := 45) (by decide) (by decide)]

private lemma terms_9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 10 (terms 8) :: terms 8 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_8, next_eq (m := 100) (by decide) (by decide)]

private lemma terms_10 : terms 10 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 11 (terms 9) :: terms 9 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_9, next_eq (m := 110) (by decide) (by decide)]

private lemma terms_11 : terms 11 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 12 (terms 10) :: terms 10 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_10, next_eq (m := 120) (by decide) (by decide)]

private lemma terms_12 : terms 12 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 13 (terms 11) :: terms 11 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_11, next_eq (m := 143) (by decide) (by decide)]

private lemma terms_13 : terms 13 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 14 (terms 12) :: terms 12 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_12, next_eq (m := 154) (by decide) (by decide)]

private lemma terms_14 : terms 14 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 15 (terms 13) :: terms 13 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_13, next_eq (m := 180) (by decide) (by decide)]

private lemma terms_15 : terms 15 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 16 (terms 14) :: terms 14 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_14, next_eq (m := 192) (by decide) (by decide)]

private lemma terms_16 : terms 16 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 17 (terms 15) :: terms 15 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_15, next_eq (m := 204) (by decide) (by decide)]

private lemma terms_17 : terms 17 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 18 (terms 16) :: terms 16 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_16, next_eq (m := 216) (by decide) (by decide)]

private lemma terms_18 : terms 18 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 19 (terms 17) :: terms 17 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_17, next_eq (m := 228) (by decide) (by decide)]

private lemma terms_19 : terms 19 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 20 (terms 18) :: terms 18 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1]
  rw [terms_18, next_eq (m := 260) (by decide) (by decide)]

theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 20 →
    (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) := by
  intro n hn1 hn20
  interval_cases n
  · have ha : a 1 = 1 := by
      rw [a, terms_0]
      rfl
    rw [ha]
    decide
  · have ha : a 2 = 4 := by
      rw [a, terms_1]
      rfl
    rw [ha]
    decide
  · have ha : a 3 = 6 := by
      rw [a, terms_2]
      rfl
    rw [ha]
    decide
  · have ha : a 4 = 16 := by
      rw [a, terms_3]
      rfl
    rw [ha]
    decide
  · have ha : a 5 = 25 := by
      rw [a, terms_4]
      rfl
    rw [ha]
    decide
  · have ha : a 6 = 30 := by
      rw [a, terms_5]
      rfl
    rw [ha]
    decide
  · have ha : a 7 = 35 := by
      rw [a, terms_6]
      rfl
    rw [ha]
    decide
  · have ha : a 8 = 40 := by
      rw [a, terms_7]
      rfl
    rw [ha]
    decide
  · have ha : a 9 = 45 := by
      rw [a, terms_8]
      rfl
    rw [ha]
    decide
  · have ha : a 10 = 100 := by
      rw [a, terms_9]
      rfl
    rw [ha]
    decide
  · have ha : a 11 = 110 := by
      rw [a, terms_10]
      rfl
    rw [ha]
    decide
  · have ha : a 12 = 120 := by
      rw [a, terms_11]
      rfl
    rw [ha]
    decide
  · have ha : a 13 = 143 := by
      rw [a, terms_12]
      rfl
    rw [ha]
    decide
  · have ha : a 14 = 154 := by
      rw [a, terms_13]
      rfl
    rw [ha]
    decide
  · have ha : a 15 = 180 := by
      rw [a, terms_14]
      rfl
    rw [ha]
    decide
  · have ha : a 16 = 192 := by
      rw [a, terms_15]
      rfl
    rw [ha]
    decide
  · have ha : a 17 = 204 := by
      rw [a, terms_16]
      rfl
    rw [ha]
    decide
  · have ha : a 18 = 216 := by
      rw [a, terms_17]
      rfl
    rw [ha]
    decide
  · have ha : a 19 = 228 := by
      rw [a, terms_18]
      rfl
    rw [ha]
    decide
  · have ha : a 20 = 260 := by
      rw [a, terms_19]
      rfl
    rw [ha]
    decide

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 20 →
    (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) :=
  h1

end Musemath.OeisA122537
