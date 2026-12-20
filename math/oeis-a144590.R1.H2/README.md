# oeis-a144590.R1.H2 — finite-range subcase (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ p : ℕ, 5 ≤ p → p.Prime → ¬ (p-2).Prime → ¬ (p-6).Prime →
  ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j*(j+1) = p

`A144590Subcase.lean` proves an honestly **non-progress**
subcase. Definitions are standard (`Nat.Prime`); no custom
definitions besides H2 itself.

Bounded audit: `j = 1` gives `q = p - 2` and `j = 2` gives
`q = p - 6`, so the hypotheses force any witness to have
`j ≥ 3`. The full statement asks for a prime at a pronic
shift below `p`, a prime-gap type assertion; no elementary
full proof was found (external check: first witness
`j ≤ 42` for all such primes `p ≤ 200000`, but that is
computation, not a proof for all `p`).

Proved instead:

1. `A144590.j_ne_one_two`: any witness `j` under the H2
   hypotheses differs from `1` and `2`.
2. `A144590.prime_of_isPrimeBool`: soundness of the own
   trial-division primality test (prime divisors up to
   `223`) at most `50000`, with completeness
   (`isPrimeBool_of_prime`) for all primes.
3. `A144590.h2_le_50000`: the conclusion for every such
   prime `p ≤ 50000`, by a 3168-entry witness table
   `(p, j)` (first witness `j ≤ 42`) in ten range
   chunks, kernel-checked for entry validity plus coverage
   over `0 ≤ n ≤ 50000` using the trial-division test to
   recognise the primes in range with `p - 2`, `p - 6`
   composite.

The full H2 and `p > 50000` are untouched.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~4m51s; checker-output-26.txt
in the loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for
`prime_of_isPrimeBool`, `j_ne_one_two` and `h2_le_50000`,
none for table/coverage checks. Compile disclosures: a first
attempt at bound `p ≤ 100000` with ten 10000-wide coverage
chunks was OOM-killed (exit 137); a twenty-chunk version
then failed after ~10min on one proof-script error
(`Nat.dvd_iff_mod_eq_zero` direction) with `sorryAx` in the
affected axioms, so the bound was reduced to `p ≤ 50000`
(ten 5000-wide chunks) and the error fixed, after which it
passed cleanly. One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix e4b7cafb, PLAN note #2803702);
handoffs/reviews not read or used; independent work. Nothing
submitted upstream (no fork blocker) — this verified
subcase is queued as Musemath entry 214 behind entries
203–213, whose GitHub approval cards expired; it must not
be claimed posted until its push is read back verified.

Scouting disclosure: stored candidate metadata reused first
(oeis-a144590, oeis-a056927, oeis-a338686 finite-range
subcases at best; oeis-a082467, oeis-a092938 unbounded),
then eight fresh step-deal batches a–h (16 deals each,
statement lines only, programmatically filtered;
JSONDecodeError deals c3, e1, e2; all scout releases
ok=True; no proof/PR/reduction/handoff bodies read). Most
deals research-level or definition-opaque (continued-fraction
digit representation oeis-a141823, Linnik/Brocard/Beal-type
steps, custom-definition sequences). This candidate was
then leased by explicit identifier.
