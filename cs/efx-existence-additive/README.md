# efx-existence-additive — subcases (entry 444, non-progress)

Stated problem (CS, Lean-check): n ≥ 1 agents share m indivisible
goods with additive nonnegative valuations; does a complete EFX
allocation (envy-free up to any good) always exist?  Known for
n ≤ 3, for m ≤ n + 3, and for 4 agents with m ≤ 10; open for
every n ≥ 4 in general.  The Lean file uses its own explicit
definitions (an allocation assigns each good to an agent; bundle
values are sums over assigned goods) and is not claimed as a
proof of the posed target; existence in general is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29 after the
usage reset): scout 8 sequential desk batches a–h (graphs,
words, automata, combinatorics, geometry, algorithms, codes,
learning; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs49.log);
29 scout releases ok=True.  Batch a hit a desk outage (HTTP 503;
the scout script dealt 8 unparseable responses before its
two-consecutive-error stop was fixed, disclosed — the 503 body
carried an error field and no lease key, and a retry then dealt
normally); batches e/g/h stopped after two held_elsewhere
errors.  othersWorking 0, crowding unverified.  Structural
candidates included identity problem in SL(3,ℤ), UFA complement
blow-up, Kolakoski complement, word equations in NP, triangle
removal, explicit vertex expanders, Gasca–Maeztu 7, compatible
triangulations, quantitative Steinitz, deterministic exact
matching, Shellsort/Pratt, edit distance, streaming LIS,
beating Gilbert–Varshamov and Dobbertin's APN conjecture, all
open research/unformalized, analysed and released with no claim;
dead ends incl. two-rule-termination, nonchalant words,
shuffle-square-two-cuts, sync-rank, firing-squad, Legendre
pair 115 and max-minimal-dominating-sets avoided as chosen target.

Search (side probes, not formalised; `efx49_search.c`, exact
enumeration of all allocations counting EFX allocations and the
minimum maximum violation, at the smallest open sizes):
* n = 4, m = 11, values uniform in 0..3, 30 random instances:
  fewest EFX allocations 34,830 of 4,194,304, minimum maximum
  violation −3.
* Structured families, 60 instances each, n = 4, m = 11: sparse
  binary (value 10 with probability 1/3) fewest 473,720;
  each good valued by exactly two agents (10 and 6) fewest
  174,949; sparse powers of two fewest 35,746.
* n = 5, m = 9, values uniform in 0..3, 60 instances: fewest
  7,795 of 1,953,125.
* Hill-climbing on the violation objective (n = 4, m = 11,
  values 0..2) reduced the EFX count 110,007 → 52,642 by step
  120 with the minimum maximum violation stuck at −2; the run
  was killed incomplete and is not used beyond that.
* Count-objective annealed climbs timed out at 240 s incomplete
  (disclosed): best counts 2,899 (n = 5, m = 9, values 0..3,
  step 264) and 7,898 (n = 4, m = 11, values 0..9, step 133).
Every instance tested had thousands of EFX allocations; no
counterexample and no general construction was found.

Proved Lean subcases, explicitly non-progress
(`EfxSubcases.lean`):
* `efx_of_envyFree`: an envy-free allocation is EFX;
* `ef1_of_efx`: an EFX allocation is EF1;
* `efx_of_bundle_card_le_one`: bundles of at most one good give
  EFX;
* `exists_efx_of_goods_le_agents`: if m ≤ n an EFX allocation
  exists (distinct agent per good);
* `exists_efx_of_disjoint_supports`: if every good is valued
  positively by at most one agent, an EFX allocation exists
  (give each good to an agent who values it);
* `exists_efx_one_agent`; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs49.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all seven printed
theorems.  Early runs had proof-script errors only (unknown
Finset lemma names, an omega goal missing the bundle-card
hypothesis instance, cast/rewrite orientation, unused-variable
warnings), fixed with no statement change; those runs' sorryAx
is not claimed.  `lake` was invoked by its elan path as it is
not on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  No handoffs/reviews/
proof bodies were read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork); Musemath entry 444 QUEUED
behind 443.  Skip efx-existence-additive as a fresh attempt
without a counterexample construction or a general existence
method for n ≥ 4.
