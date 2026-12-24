# online-makespan-four-machines — subcases (entry 419, non-progress)

Stated problem (CS, Lean-check): jobs arrive one by one and
each must be put at once on one of four equal machines; find
the best competitive ratio for the makespan. Known between
about 1.73254 (claimed lower bound) and 26/15; an answer
improves 26/15 or proves a lower bound above 1.7325392.
The Lean file uses its own explicit definitions (loads as
rationals, assignment `Fin 5 → Fin 4` for the adversary).
Not claimed as a proof of the posed target; the open
interval is untouched.

Genuine attempt (bounded, honest): scout 8 sequential desk
batches a–h (databases, compilers, robotics, vision,
security, parallel, online, type; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs24.log); batches a–e and h matched
nothing (two consecutive nothing_matches each, no lease),
parallel gave LOCAL colouring variants and online gave
Santa Claus / submodular / Directed Steiner Tree, all open
research, 5 scout releases ok=True, crowding unverified.
Stored catalogue reused for the chosen candidate. Chosen
online-makespan-four-machines, explicit lease prefix
7a1a6bae, ID matched character-for-character,
othersWorking 1, points 0, crowding unverified,
PLAN #3089965, result #3090026, working release ok=True
(6 releases ok=True total). Dead ends incl. track avoided.

Search (side probes, not formalised): exact adversary-tree
search — adversary chooses job size, algorithm chooses a
distinct-load placement, value is the guaranteed maximum
ratio along the path with optimal makespan computed by exact
partition — over sizes {1,2} depth 8, {1,2,3} depths 7 and
9, {1,2,3,4} depth 6, {2,3,4,5,6} depth 6, {3,4,5,6}
depth 8, {4,5,6,7,8} depth 7: every tree guaranteed only
3/2. No lower-bound improvement and no upper-bound
construction was found; the known bounds need far larger
adversaries / algorithms.

Result — explicitly non-progress (`MakespanSubcases.lean`):
- `exists_load_ge_quarter`: some machine carries at least a
  quarter of the total load;
- `list_scheduling_criterion`: if `4M - 3p ≤ total ≤ 4·opt`
  and `p ≤ opt` then `M ≤ 7/4 · opt` (Graham's bound in
  criterion form);
- `adversary_three_halves`: four unit jobs then a job of
  size 2 force a prefix load ≥ 2 (optimum 1) or a final
  load ≥ 3 (optimum 2);
- `main_subcase`: combined form.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs24.txt; first run proof-script errors
only — simp forms and a surjectivity lemma name — fixed, no
statement change, that run's sorryAx not claimed; one
lake-not-on-PATH invocation before checking), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms [propext, Classical.choice, Quot.sound] for all
four printed theorems.

Entry 419 QUEUED behind 418, no posting/card attempted;
nothing upstream (no fork). Next entry 420. Usage ~79% at
dispatch, resets 29 Dec 17:16 GMT; end figure
parent-measured. Skip online-makespan-four-machines as
fresh attempt without a large-adversary / algorithm method.
