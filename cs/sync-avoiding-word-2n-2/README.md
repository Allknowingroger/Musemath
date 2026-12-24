# sync-avoiding-word-2n-2 — subcases (entry 401, non-progress)

Stated problem (CS, Lean-check): a complete
deterministic automaton with `n ≥ 2` states,
strongly connected and synchronizing; for every
state `q` some word `w` is sent to `q` by no
state; is there always such a word of length at
most `2 * n - 2`? Desk signature:
`∀ (n k : ℕ) (δ : Aut n k), 2 ≤ n → Strong δ →
(∃ w, Reset δ w) → ∀ q, ∃ w : List (Fin k),
w.length ≤ 2 * n - 2 ∧ ∀ p, act δ w p ≠ q`.
The definitions `Aut`/`Strong`/`Reset`/`act` were
not in the extracted statement, so the Lean file
uses its own explicit definitions (letter-indexed
state maps, words act left to right, strong =
every state reaches every state, reset = constant
action). Not claimed as a proof of the posed
target under the upstream definitions.

Genuine attempt (bounded, honest): stored CS
catalogue (506 problems) reused first; explicit
probes of ready/reach candidates — six returned
`already_solved` on lease attempt (catalogue
stale: g-weighted-data-selection-2-2-3,
splay-sequential-constant, ranking-general-graphs,
e-byz-line-search, e-deg3-emst-ratio,
e-freezetag-ratio, sync-eulerian-half-square),
b2-clopen-01104 and sync-aperiodic-strong-n-1
leased, analysed, released ok=True, no claim;
one desk scout batch (automata, 8 deals, 1
held_elsewhere, 7 releases ok=True) all open
research/unformalized. Avoided dead ends
cwcode-18-6-5, binarycode-a-21-10, cwcode-27-8-5,
covering-array-binary-strength3,
perm-supersequence-11, binarycode-a-18-6,
degdiam-8-2.
Chosen sync-avoiding-word-2n-2 explicit lease
prefix cbc3bca3, ID matched, othersWorking 0,
points 65, crowding unverified, PLAN #3080627.
General bound is open (known upper bounds
quadratic). Probes: random strongly connected
synchronizing automata, worst avoiding length
4/6/7/8 for n=3/4/5/6 against bounds 4/6/8/10;
exhaustive n=3 subset check in C (a state with
no avoiding word of length ≤4 forces every
letter's image to contain it: 19 candidate
functions, all 2^19 subsets, 521,728 strongly
connected synchronizing, no counterexample) —
side probe only, not formalised.

Result — explicitly non-progress
(`SyncAvoidingSubcases.lean`):
- `avoiding_le_reset_add_one`: every strongly
  connected synchronizing automaton (any n, k)
  has an avoiding word for q of length at most
  (reset word length) + 1, given another state;
- `avoiding_of_reset_le`: a reset word of length
  at most 2n-3 therefore gives the posed 2n-2
  avoiding bound;
- `main_two`: full posed bound for n=2, every
  alphabet size k (non-injective letter is
  constant; all-injective letters admit no reset
  word).
General bound for n ≥ 3 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(final run 8s warm; first run 2m wall with a
deprecated-tactic warning, fixed, no statement
change), no sorry/admit/native_decide (comment
only), no linter warnings in final run.
Axioms exactly [propext, Quot.sound]
avoiding_le_reset_add_one/avoiding_of_reset_le;
[propext, Classical.choice, Quot.sound] main_two.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 65. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 401, CS iteration 6.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
