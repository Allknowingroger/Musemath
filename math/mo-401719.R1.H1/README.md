# mo-401719.R1.H1 subcases (explicitly non-progress)

Target H1: for every nonzero integer `a`, `Real.exp (a : ℝ)` is
irrational.

Proved here, independently, sorry-free Lean (standard axioms only
`[propext, Classical.choice, Quot.sound]`, no `native_decide`; the
word appears only in a doc comment):

- `exp_one_irrational` / `exp_int_one_irrational`: `exp 1` is
  irrational, via the exp series: for `N ≥ 2` the tail
  `∑' k, 1/(N+1+k)!` is positive and at most `1/(N * N!)`
  (`tail_pos`, `tail_le`, using `(N+1)! (N+1)^k ≤ (N+1+k)!`), so
  `N! * exp 1` lies strictly between the integer `N!` times the
  partial sum and that integer plus `1/N < 1`; hence `exp 1`
  cannot be rational with denominator dividing `N!`.
- `exp_neg_one_irrational` / `exp_int_neg_one_irrational`:
  `exp (-1)` is irrational, as the reciprocal of `exp 1`.
- `exp_int_pos`, `exp_int_neg_eq_inv`: positivity and the
  reciprocal relation for general integer exponents.

The general nonzero integer case (`|a| ≥ 2`) is untouched.
Explicitly non-progress.

Crowding unverified: desk metadata carries no open-PR count;
othersWorking 0 at lease. Handoff/review bodies not read or used;
no upstream code read/copied; independently written. Nothing
submitted upstream; queues as Musemath entry 195 behind entries
175–194 posting/queued.
