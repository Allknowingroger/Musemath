# positional-nash-reachability-games — subcases (entry 453, non-progress)

Stated problem (CS, Lean-check): a finite turn-based game, each vertex
owned by one of several players, each player with a target set,
winning if the play from a fixed start vertex visits it; a positional
profile chooses one successor at each vertex and is a Nash equilibrium
if no losing player can win by deviating alone with any
history-dependent strategy.  Does every such game have a positional
Nash equilibrium?  Known from the statement: yes when targets are
absorbing, pure equilibria with memory always exist, and the
positional non-absorbing case is open.  The Lean file uses its own
explicit definitions and is not claimed as a proof of the posed
target; the general question is untouched.  A unilateral deviation is
modelled by the reachability relation `Step` (deviator chooses at own
vertices, profile forced elsewhere), which is exactly what a
history-dependent deviation can achieve against a positional profile.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", usage 0% at dispatch, resets 5 Jan 18:18 GMT):
scout 8 sequential desk batches a–h (graphs, words, automata,
combinatorics, geometry, algorithms, codes, learning; Lean-check),
statement lines only via allowlist extraction, lease IDs saved
immediately (leasescs58.log).  Batches a–b stopped after two
consecutive unparseable JSONDecodeError deals each (4 such deals, no
lease identifier saved, disclosed); batches c–e dealt 3–4 candidates
then two held_elsewhere errors each; batches f–h dealt 6–8.  All 30
non-chosen scout leases released ok=True; chosen
positional-nash-reachability-games kept on its dealt lease.
Structural candidates analysed and released with no claim (two-head
automata, unambiguous CFG equivalence, Erdős girth, Gasca–Maeztu 7,
polyomino tiling, exact matching, LZ77, Shannon capacity, Simes,
ReLU width, LPN, juntas, halfspaces, and others; done problems
g-thomasse-charbit, shannon-capacity-computable, crooked-nonquadratic,
e-lis-stream skipped).  othersWorking 0 at lease, points 50,
PLAN #3355029.

GitHub search (user steer 2026-12-29 19:57/19:58 GMT: search all of
GitHub for each problem; exact ID/title, metadata only): upstream
lefttosolve2/open-math-agents exact-ID search 0 PRs/issues; all-GitHub
exact-ID search 0 PRs/issues, exact-title search 0, repository search
0; code search exact ID 15 hits, path/repo metadata only — upstream
reductions/positional-nash-reachability-games.R2.lean, .R3.lean and
.R3.H1/H2/H4.R1 variants, a proofs/ path for variant
positional-nash-reachability-games.R2.H1.R1.H2.R1.H1.lean (so a
reduction variant has a proof on upstream main by path metadata),
data/cs_lean.json, and catalogue/dossier mirrors elsewhere; no
proofs/positional-nash-reachability-games.lean exact-ID proof path
and no exact-ID/title PR anywhere.  Verdict: exact target not covered
by an exact-ID PR, but crowded at variant level upstream; these
non-progress subcases are Musemath-only regardless.  No
bodies/code/diffs/handoffs read, nothing inadvertently seen, nothing
copied.

Search (side probes, not formalised except the subcases below;
`nash58_search.py`, `nash58_search2.py`, `nash58_exh.c`): a profile
is checked by deviation reachability against the fixed profile.
Exhaustive: all 110,592 two-player games on 3 vertices with outdegree
at most 2; all 20,480,000 two-player and 1,105,920,000 three-player
games on 4 vertices with outdegree at most 2 (start owner fixed by
player permutation) — every game has a positional equilibrium.
Random: 113,000 games on 4–8 vertices, 2–4 players, outdegree at
most 2–3 — none without an equilibrium.  Annealed search minimising
the number of positional equilibria (30 restarts x 4,000 mutations
per size): best counts 2 (5 vertices/3 players, 6/4, 8/3), 4 (6/3,
7/3), never 0; the 8-vertex/4-player run timed out at 280 s
incomplete, disclosed, not claimed.  No counterexample and no
general construction found.

Proved Lean subcases, explicitly non-progress (`NashSubcases.lean`),
under own explicit definitions (`Game`, `IsProfile`, `Wins`, `Step`,
`CanWin`, `IsNE`):
* `wins_of_start_mem_target`: start in target implies a win;
* `canWin_of_wins`: the profile play is a deviation path;
* `canWin_congr`: deviation-reachability depends only on the profile
  at vertices not owned by the deviator;
* `wins_of_canWin_of_forced`, `wins_of_canWin_of_owns_none`,
  `wins_of_canWin_of_deterministic`: forced deviations, a player
  owning no vertex, and deterministic games admit no profitable
  deviation;
* `isNE_of_all_win`, `exists_profile`;
* `exists_isNE_of_deterministic`,
  `exists_isNE_of_start_mem_all_targets`, `exists_isNE_of_isEmpty`:
  equilibria exist in those cases;
* `main_subcase`: combined form.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs58.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twelve printed
theorems.  Early runs had proof-script errors only (dot-notation
namespace, induction hypotheses needing generalisation, unused
variable warnings), fixed with no statement change; those runs'
sorryAx is not claimed.  `lake` was invoked by its elan path.

Exact-ID GitHub verdict as above, othersWorking 0 at lease,
independently written.  No handoffs/reviews/proof bodies were read or
used, nothing inadvertently seen.  Nothing submitted upstream (no
fork); Musemath entry 453 QUEUED behind 452.  Skip
positional-nash-reachability-games as a fresh attempt without a new
counterexample search (larger/exact encoding) or construction method.
