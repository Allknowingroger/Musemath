# oeis-a242442.R1.H2.R2.H2 subcases (explicitly non-progress)

Target H2: for every prime `p ≥ 29` and `s = 1` or `s = 5` there
are odd `u, v` and `w` with `w % 6 = s` and
`4 * (1 * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2`.

Proved here, independently, sorry-free Lean (standard axioms only):

- `finite_range`: the finite range `29 ≤ p < 200` (37 primes, both
  values of `s`, 74 witnesses), by an explicit witness table
  `(p, s, u, v, w)` (smallest such `w`, then smallest odd `v`, each
  case) checked entry by entry with `norm_num`; table coverage is
  kernel `decide`. No `native_decide` (the word appears only in a
  doc comment).
- `odd_w_of_odd_u`: in any solution with `u` odd, `w` is odd.
- `sq_mod_three`: in any solution, `w ^ 2 % 3 = p ^ 2 % 3`.
- `w_lt_two_p`: in any solution with `u, v` odd, `w < 2 * p`.

The general range of primes `p ≥ 29` is untouched. Explicitly
non-progress.

Crowding unverified: desk metadata carries no open-PR count;
othersWorking 0 at lease. Handoff/review bodies not read or used;
no upstream code read/copied; independently written. Nothing
submitted upstream; queues as Musemath entry 194 behind entries
175–193 posting/queued.
