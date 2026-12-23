# oeis-a181715.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `L`, there is `p` such that
`(2^i * (p-1) + 1)` is prime for all `i < L`
(Cunningham-chain type).

Explicitly **non-progress subcases** (bounded
audit: no elementary full proof), chosen under
the user's 2026-12-23 easy-problem steer:
conclusion for every `L <= 7` with the single
explicit witness `p = 16651`, whose seven chain
values `16651, 33301, 66601, 133201, 266401,
532801, 1065601` are prime by `norm_num`
primality certificates. Necessary conditions:
any witness `p` is prime when `1 <= L` and odd
when `4 <= L` (`p = 2` fails at `i = 3`, giving
`9`); recurrence `2 * v_i = v_{i+1} + 1`.
`L > 7` and full H1 untouched. Definitions
standard (`Nat.Prime`).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (about 6s,
checker-output-79.txt in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), no linter warnings. Axioms
[propext, Classical.choice, Quot.sound]
chain_prime/finite_range/h1_subcase,
[propext, Quot.sound] prime_of_witness/
odd_of_witness, [propext] recurrence.
Compile: first design (own trial-division test,
divisors 2..1050) hit heartbeat timeouts;
replaced by `norm_num` certificates, plus a
proof-script fix in prime_of_witness; no
statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read
or used. Nothing submitted upstream (no fork);
queued in Musemath as entry 267 behind 266.
