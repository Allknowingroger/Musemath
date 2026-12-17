# oeis-a033919.R1.H2 subcases (explicitly non-progress)

Target H2: for every `k` with `k % 4 = 3` and `k < 78557` there is
`m` with `k + 2 ^ m` prime.

Proved here, independently, sorry-free Lean (standard axioms only):

- `finite_range`: the finite range `k < 300` (75 values), by an
  explicit witness table `(k, m)` (smallest `m` each case; largest
  witness prime `287 + 2^29 = 536871199`). Primality checked by
  `norm_num` prime certificates, no `native_decide`. Plain kernel
  `decide` on `536871199` ran out of memory in a preliminary test,
  disclosed; coverage of the table is kernel `decide`.
- `not_prime_add_one`: `m = 0` never works for `k > 3`, `k % 4 = 3`.
- `mod_four_of_two_le`: `m ≥ 2` gives `(k + 2^m) % 4 = 3`.
- `mod_four_one`: `m = 1` gives `(k + 2) % 4 = 1`.

The full range `k < 78557` is untouched (300/78557 of the range by
bound, 75 of ~19639 values). Explicitly non-progress.

Crowding unverified: desk metadata carries no open-PR count;
othersWorking 1 at lease. Handoff/review bodies not read or used;
no upstream code read/copied; independently written. Nothing
submitted upstream; queues as Musemath entry 193 behind entries
175–192 posting/queued.
