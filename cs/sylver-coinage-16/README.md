# sylver-coinage-16 — subcases (entry 420, non-progress)

Stated problem (CS, Lean-check): in Sylver coinage players
alternately name positive integers; a number may not be named
if it is a sum (with repetition) of numbers already named, and
whoever names 1 loses. Who wins after the opening move 16?
Known: every reply up to 36 certified answered and reply 38
answered by search, but the opening is undecided; a finite
certificate alone cannot suffice since replies are unbounded.
The Lean file uses its own explicit definitions
(representability as an inductive semigroup closure, legality
as positive and not representable). Not claimed as a proof of
the posed target; Win/Lose {16} is untouched.

Genuine attempt (bounded, honest): scout 8 sequential desk
batches a–h (optimization, cryptography, bioinformatics,
graphics, numerical, games, combinatorics, algorithms;
Lean-check), statement lines only via allowlist extraction,
lease IDs saved immediately (leasescs25.log); 22 scout
releases ok=True (several held_elsewhere / nothing_matches /
JSONDecodeError deals with no lease), othersWorking 0,
crowding unverified. Structural candidates included learning
juntas, tensor PCA, Kesten–Stigum, slow-server threshold,
Sylver coinage 16, Borel games, sample compression, Erdős
girth, Conforti–Cornuéjols, planar 3-edge-colourability and
vertex enumeration, all open research, analysed and released
with no claim; dead ends incl. makespan avoided. Chosen
sylver-coinage-16, explicit lease prefix cd8bb43a, ID matched
character-for-character, othersWorking 0, points 107,
crowding unverified, PLAN #3090204, result #3090560,
working release ok=True (23 releases ok=True total).

Search (side probes, not formalised): exact gap-set game
solver for replies r to {16} with gcd(16, r) = 1, where the
state is the finite set of non-representable positive integers
(gaps), a move names a gap above 1 (naming 1 loses), and the
new gap set is recomputed exactly. For odd replies
r = 3, 5, 7, 9, 11, 13, 15 the player to move after the reply
(the opener) has a forced win, with memoised state counts
2, 144, 48, 483, 25,633, 164,047 and 511 respectively — so
those replies lose against best play, consistent with the
known certified replies. The naive solver then timed out at
280 s on reply 17 without a result, and a bitmask
reimplementation with strong-move ordering also timed out at
170 s on reply 17 without a result;
neither incomplete run is used. Even replies and the
unbounded-reply (Quiet-End) part were not settled by this
search.

Result — explicitly non-progress (`SylverSubcases.lean`):
- `rep_mono` / `legal_anti`: representability is monotone in
  the named set, legality antitone;
- `legal_singleton_sixteen`: after 16 alone, legal replies
  are exactly the positive non-multiples of 16;
- `no_legal_of_one_mem`: if 1 has been named there are no
  legal moves;
- `rep_of_ge_of_mem`: if `a` and `a + 1` are named, every
  `n ≥ a * (a - 1)` is representable;
- `legal_lt_of_sixteen_seventeen`: if 16 and 17 are named,
  every legal move is below 240 (finiteness);
- `main_subcase`: combined form.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs25.txt; first run proof-script errors only
— omega on nonlinear terms and an over-general congruence
form — fixed with no statement change to the subcases, that
run's sorryAx not claimed; one lake-not-on-PATH invocation
before checking), no sorry/admit/native_decide, no linter
warnings in the final run. Axioms: none for `rep_mono` and
`no_legal_of_one_mem`, [propext] for
`legal_singleton_sixteen`, [propext, Quot.sound] for
`rep_of_ge_of_mem`, [propext, Classical.choice, Quot.sound]
for `legal_lt_of_sixteen_seventeen` and `main_subcase`.

Entry 420 QUEUED behind 419, no posting/card attempted;
nothing upstream (no fork). Next entry 421. Usage ~79% at
dispatch, resets 29 Dec 17:16 GMT; end figure
parent-measured. Skip sylver-coinage-16 as fresh attempt
without a Quiet-End / unbounded-reply method.
