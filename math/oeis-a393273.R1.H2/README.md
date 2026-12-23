# oeis-a393273.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `128 ≤ n` and `j ≤ n`,
`(Nat.nth Nat.Prime (j+2) -
Nat.nth Nat.Prime (j+1)) / 2
≤ n / Nat.sqrt (Nat.sqrt n)`.
Bounded audit: this is a prime-gap bound
(gap after the `(j+1)`-st prime against
`n / n^(1/4)`); no elementary full proof
was found. This entry proves honestly
non-progress subcases:

* the conclusion for every
  `128 ≤ n ≤ 10000` and `j ≤ n`, by a
  certified list of the first `10003`
  primes (last `104761`): completeness
  in 21 segments of width `5000` by own
  trial division (primes `≤ 331`,
  soundness and completeness proved),
  adjacent gaps `≤ 72` kernel-checked,
  and `Nat.nth Nat.Prime k =
  primeList[k]` for `k < 10003` by
  induction via
  `Nat.isLeast_nth_of_infinite`;
* a criterion: any `128 ≤ n`, any `j`,
  with gap `≤ 84` satisfies the
  conclusion, since the right side is
  `≥ 42` for `n ≥ 128`;
* necessary conditions: the conclusion
  forces gap
  `≤ 2 * (n / sqrt (sqrt n)) + 1`, and
  `3 ≤ sqrt (sqrt n)` for `n ≥ 128`.

`n > 10000` outside the criterion and
the full H2 are untouched. Definitions
are standard (`Nat.nth`, `Nat.sqrt`).

Verification: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0
(4m06s; checker-output-52.txt in the
loop workspace), no `sorry`/`admit`/
`native_decide`, `#print axioms`
[propext, Classical.choice,
Quot.sound] for finite_range, criterion,
necessary_of_conclusion, H2_subcase and
nth_prime_eq_get, none for
primeList_adj/seg0_filter. `decide +kernel` segment
checks and raised `maxRecDepth`
disclosed. Compile: first runs
proof-script errors only (imports,
range' existential form, append
associativity, seg20 width), fixed, no
statement change; one earlier design
deciding primality of all list entries
was killed as too slow and replaced by
segment membership. One Lean file, no
claim.json.
Crowding unverified (desk metadata
carries no open-PR count;
othersWorking 0, points 9, lease prefix
138270f6, PLAN note #3004212, result
note #3004815, lease released ok=True); handoffs/reviews not
read or used; independent work.
Nothing submitted upstream (no fork
blocker).

Scouting disclosure: eight fresh
sequential step-deal batches a–h (cap
~8 set before scouting; 8 deals each;
statement-lines only; JSONDecodeError
b1, c7, g5; lease IDs saved
immediately to leases52.log; all scout
releases ok=True; oeis-a092938 not
re-leased; no proof/PR/handoff bodies
read). First choice
oeis-a188542.R1.H2 returned
`held_elsewhere` on explicit lease
(twice), skipped; a393273 leased
explicitly instead. Assessed not
taken: open/research/definition-opaque
batch candidates, incl.
oeis-a308617.R2.H1, oeis-a333512.R1.H1,
oeis-a380137.R1.H1 (definition-opaque
digit product), OeisA259667.
