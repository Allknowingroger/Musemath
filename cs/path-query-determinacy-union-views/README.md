# path-query-determinacy-union-views — subcases (entry 446, non-progress)

Stated problem (CS, Lean-check): on a finite directed graph, `qₖ`
returns the pairs joined by a walk of exactly `k` edges and `q_S`
the pairs joined by a walk whose length lies in the finite set `S`.
Given views `q_{S₁}, …, q_{Sₙ}` and `k ≥ 1`, is it decidable
whether the views determine `qₖ`?  Decidability is known for `k`
above an explicit exponential bound (Francis) and for single-length
views (Afrati); the small-`k` union case is open.  The Lean file
uses its own explicit definitions and is not claimed as a proof of
the posed target; decidability in general is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04
GMT "Double thinking time", loop restarted 2026-12-29 after the
usage reset, usage 0% at dispatch, resets 5 Jan 18:18 GMT):
scout 8 sequential desk batches a–h (sorting, matrices, hashing,
languages, verification, compilers, streaming, robotics;
Lean-check), statement lines only via allowlist extraction, lease
IDs saved immediately (leasescs51.log); 10 scout releases ok=True.
Six fields matched nothing (two consecutive nothing_matches each,
stopped per the desk-error rule, no lease); batch d dealt 8 and
batch e dealt 2 before two held_elsewhere errors.  Stored
catalogue then reused: sync-merge-given-state-linear and
sync-random-sqrt-n returned reported_solved_elsewhere on explicit
lease attempt (no lease taken, disclosed), and
path-query-determinacy-union-views was leased explicitly.
othersWorking 0 throughout, crowding unverified.  Structural
candidates from scouting (shuffle squares, MIX, co-context-free
period growth, timed separability, nonchalant words, primitive
words, SL(3,ℤ) membership, sync-aperiodic, bounded arithmetic)
were analysed and released with no claim; dead ends incl.
binary-q-fano-plane avoided as chosen target.

Search (side probes, not formalised except the subcases below;
`pathquery51_search.py`, `pathquery51_search.c`):
* Exhaustive over all directed graphs on 2 and 3 vertices, 18 view
  families, `k ≤ 4`: most families admit small counterexamples.
  The recurring one is the 2-cycle versus the 2-cycle with a loop,
  which agree on every view meeting both parities.
* All 65,536 directed graphs on 4 vertices for the 14
  apparently-determined cases from the 3-vertex data: every case
  that survived is a singleton view or a composition
  `q_{a+b} = q_a ∘ q_b` (e.g. `{2}` determining `q₄`,
  `{{1,3},{2}}` determining `q₂` and `q₄`); the rest fell to
  explicit 4-vertex counterexamples, each re-verified exactly in
  Python (the C search hashes signatures, so hash collisions were
  checked and none occurred).
* Random-graph signature search, 60,000 graphs at each of
  `n = 5, 6, 7, 8`, for views `{{2,4}}`, `{{3,5}}`, `{{2,6}}`,
  `{{4,6}}`, `{{1,3,5}}`, `{{2,4},{3,5}}` at the next lengths
  (`k = 4..10`): counterexamples found in every family at almost
  every `n` (the sole exception, `{{2,4},{3,5}}` at `k = 6, 7`,
  `n = 8`, had counterexamples at `n = 5, 6, 7`).
No nontrivial determinacy criterion and no decidability route was
found; the two general obstructions below were isolated from the
data.

Proved Lean subcases, explicitly non-progress
(`PathQuerySubcases.lean`):
* `reach_add`: `q_{a+b} = q_a ∘ q_b` as relations;
* `determines_add`, `determines_mul_singleton`: determinacy is
  closed under addition of lengths, so a singleton view `{d}`
  determines every `q_{md}`;
* `determines_mono`, `query_determined_of_forall`: adding views
  preserves determinacy, and determinacy of each length in `T`
  determines the union query `q_T`;
* `not_determines_of_residue_complete`: if every view meets every
  residue class modulo some `d ≥ 2`, the views determine no `qₖ`
  (`k ≥ 1`) — a directed `d`-cycle and the complete digraph have
  the same views but different `qₖ`;
* `not_determines_of_all_gt`: if every view length exceeds
  `k ≥ 1`, the views do not determine `qₖ` — a directed path of
  length `k` and the empty graph have the same (empty) views;
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs51.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms [propext, Quot.sound]
for reach_add / determines_add / determines_mul_singleton /
not_determines_of_residue_complete, none for determines_mono /
query_determined_of_forall, [propext, Classical.choice,
Quot.sound] for not_determines_of_all_gt / main_subcase.  Early
runs had proof-script errors only (singleton-membership
elaboration, the `Fact (1 < d)` instance for `ZMod d`, cast and
simp forms), fixed with no statement change; those runs' sorryAx
is not claimed.  `lake` was invoked by its elan path as it is not
on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 446 QUEUED behind 445.  Skip
path-query-determinacy-union-views as a fresh attempt without a
new determinacy-characterisation or decidability method.
