# shannon-capacity-computable — subcases (entry 416, non-progress)

Stated problem (CS, Lean-check): for a finite graph G,
Θ(G) = sup_k α(G^⊠k)^(1/k); is there an algorithm outputting
a rational within 1/(m+1) of Θ(G)? Open; lower semicomputable
by definition, upper approximation unknown. The Lean file uses
its own explicit definitions. Not claimed as a proof of the
posed target; computability is untouched.

Genuine attempt (bounded, honest): 8 sequential desk scout
batches a–h (approximation, distributed, quantum, logic,
geometry, learning, codes, algorithms; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs21.log), 46 scout releases ok=True
(several held_elsewhere/JSONDecodeError, no lease),
othersWorking 0 in scouting, crowding unverified. Structural
candidates analysed/released, no claim: online makespan,
best-fit random order, deterministic MIS, one-rule SRS
decidability, flip graph 3D, polyomino tiling, Shannon
capacity, q-Fano plane, Shellsort Pratt. Rest open research/
unformalized or prior dead ends. Chosen
shannon-capacity-computable, explicit lease prefix 059771f9,
ID matched character-for-character, othersWorking 1,
points 107, crowding unverified, PLAN #3088542, result
#3088708, working lease released ok=True (47 releases
ok=True total).

Search (side probe, not formalised; `shannon21_search.py` in
the CS workspace): exact branch-and-bound independence
numbers α(C5)=2, α(C5^⊠2)=5, α(C7)=3, α(C7^⊠2)=10,
α(Petersen)=4; the Petersen strong-square computation timed
out at 120s incomplete and was not used. No
upper-approximation method was found; Lovász theta / Haemers
bounds are known computable upper bounds but not always
tight (per desk statement).

Result — explicitly non-progress (`ShannonSubcases.lean`):
- `indep_prod`: product of independent sets is independent
  in the strong product;
- `exists_indep_sq_card`: independent set of size a yields
  one of size a^2 in the strong square
  (supermultiplicativity, existential form);
- `card_le_one_of_complete`: complete graph independent
  sets have at most one vertex;
- `indep_univ_of_edgeless`: edgeless graph whole vertex set
  independent;
- `c5_indep`, `c5_sq_indep`, `c5_sq_card`: {0,2} independent
  in C5, explicit 5-set independent in its strong square,
  cardinality 5 (Θ(C5) ≥ √5 lower-bound witness data).

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs21.txt; first run proof-script error only
— subst form in indep_prod, unused omega warnings — fixed,
no statement change, that run's sorryAx not claimed), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms [propext, Classical.choice, Quot.sound] all
printed theorems except c5_sq_card [propext, Quot.sound].

Crowding unverified (no open-PR count in desk metadata),
othersWorking 1 on explicit lease, points 107.
Handoffs/reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream (no fork).
Entry 416, CS iteration 21, QUEUED behind 415. Usage ~79%
at dispatch, resets 29 Dec 17:16 GMT; end figure to be
measured by parent.
