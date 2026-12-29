# ufa-complement-exponential — subcases (entry 450, non-progress)

Stated problem (CS, Lean-check): is there `c > 0` such that, for
infinitely many `n`, some `n`-state unambiguous finite automaton
(UFA) over `{0,1}` has a complement needing at least `2^(c*n)`
states even as a nondeterministic automaton?  Known bounds from
the statement: quasi-polynomial lower bound, `poly(n) * 2^(n/2)`
upper bound.  The Lean file uses its own explicit definitions
(`NFA` with Finset-valued transitions, `RunsFrom`, `PathFrom`,
`Unambiguous`, `Deterministic`, subset construction) and is not
claimed as a proof of the posed target; the exponential question
is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29 after the usage
reset, usage 0% at dispatch, resets 5 Jan 18:18 GMT): scout 8
sequential desk batches a–h (trees, matrices, graphs, words,
automata, combinatorics, geometry, algorithms; Lean-check),
statement lines only via allowlist extraction, lease IDs saved
immediately (leasescs55.log); 22 scout releases ok=True; batches
a/b returned `nothing_matches` twice each (no lease), batches
e/f/g stopped after two consecutive unparseable JSONDecodeError
deals each (6 such deals, no lease identifier saved, disclosed),
held_elsewhere deals in c/h had no lease.  Structural candidates
(K6-minor-free homomorphism-distinguishing closure, Erdős girth,
Conforti–Cornuéjols, explicit vertex expanders, unambiguous CFG
equivalence, indexed word problem, SL(3,ℤ) identity/subgroup
membership, sync testing, LZ77 pattern matching, exact matching,
triangle detection, streaming reachability) were analysed and
released with no claim; dead ends incl. kolakoski-complement,
max-minimal-dominating-sets, legendre-pair-115, g-thomasse-charbit,
surjective-ca-dense-periodic and sync-rank-conjecture avoided as
chosen target.  ufa-complement-exponential, dealt in batch d and
released, was then leased explicitly.  othersWorking 0
throughout, crowding unverified.

Search (side probes, not formalised except the subcases below;
`ufa55_search.py`, `ufa55_search2.py`):
* Exact enumeration of all binary NFAs: `n = 2` — 642 of 1,024
  are unambiguous, max minimal complement DFA size 4 = `2^2`;
  `n = 3` — 501,508 of 2,097,152 unambiguous, max complement DFA
  size 8 = `2^3` (216 attaining it).
* Hill-climbing over unambiguous NFAs maximising complement DFA
  size: `n = 6` best 33 of 64 (greedy fooling set for the
  complement NFA size 4); `n = 8` best 8; `n = 10` best 22.  The
  first combined run timed out at 280 s during `n = 12`, which is
  not claimed.
* Simulated annealing from random DFAs: `n = 6` reached complement
  DFA size 64 = `2^6` (all subsets reachable and distinguishable;
  independently re-verified unambiguous with complement DFA
  (64, 64); best greedy fooling set found for its complement NFA
  has size 4, from 49,573 candidate pairs with words of length
  at most 7, 300 shuffles); second seed 44.  `n = 8` best 16,
  `n = 10` best 13 — the search degraded at larger `n` and the
  run was stopped during `n = 12`, not claimed.  Greedy fooling
  sets stayed at size at most 4 throughout, far from exponential:
  large complement DFA size at `n = 6` does not by itself give a
  large complement NFA lower bound.
No exponential family and no subexponential upper bound was found.

Proved Lean subcases, explicitly non-progress
(`UfaSubcases.lean`), under own explicit definitions:
* `runsFrom_append`: runs split at any word boundary;
* `fooling_le_card`: a fooling set of size `k` for the accepted
  language forces at least `k` states in any NFA accepting it;
* `mem_subsetRun`: subset-construction characterisation;
* `accepts_subsetComplement`: the subset DFA (states `Finset σ`)
  accepts exactly the complement;
* `card_subsetComplement_states`: it has `2 ^ card σ` states;
* `unambiguous_of_deterministic`,
  `unambiguous_subsetComplement`: deterministic automata, hence
  the subset complement, are unambiguous;
* `accepts_complement_of_deterministic`: flipping acceptance of a
  deterministic automaton accepts the complement with the same
  states;
* `main_subcase`: combined form.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs55.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms
[propext, Classical.choice, Quot.sound] for all nine printed
theorems.  Early runs had proof-script errors only (decidability
instance for the subset step, fixed by Finset-valued transitions;
placeholder equality in the determinism argument; structure-eta
mismatch for flipped acceptance; subset-step unfolding), fixed
with no statement change; those runs' sorryAx is not claimed.
`lake` was invoked by its elan path as it is not on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 450 QUEUED behind 449.  Skip
ufa-complement-exponential as a fresh attempt without a new
exponential-family construction or subexponential upper-bound
method.
