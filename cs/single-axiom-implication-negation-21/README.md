# single-axiom-implication-negation-21 — subcases (entry 442, non-progress)

Stated problem (CS, Lean-check): write `C x y` for "x implies y"
and `N x` for "not x".  Take the single axiom
`CCCpNqrCCCCsNstCrqCsq` together with substitution and modus
ponens.  Can every tautology built from `C` and `N` be derived?
Meredith found an axiom of this length (21 symbols) in 1953;
whether this other formula works is open (B. Fitelson and
collaborators, 2026).  The Lean file uses its own explicit
definitions (`Formula`, `subst`, `eval`, `axiomFormula`,
`Derivable`) and is not claimed as a proof of the posed target;
completeness is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (verification, type, proof, complexity, strings,
automata, learning, optimization; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs47.log); 30 scout releases ok=True (batch a four
JSONDecodeError deals with no lease saved, b/e nothing_matches
twice, d/h stopped after two desk errors, held_elsewhere deals
with no lease), othersWorking 0, crowding unverified.  Structural
candidates included linear-constraint-loop termination, GKAT
completeness, C² interpolants, K-degrees, AM vs NP, word
equations in NP, unambiguous CFG equivalence, sample
compression, ReLU width and MMS constant, all open
research/unformalized, analysed and released with no claim; dead
ends incl. anti-recurrence-bounded, srs-aaa-babb,
boolean-identity, little-shift, sync-rank, rich-words and shear
avoided as chosen targets.

Search (side probes, not formalised except the weakening
derivation; `axiom47_search.py`, `axiom47_counter2.py`):
* Condensed detachment (unify the antecedent of a derived
  implication with a derived formula; canonical renaming):
  size cap 80 gave 1/2/6/15/43/237 new formulas in rounds 1–6
  (305 total); size cap 100 gave 365 total by round 6 and 7,928
  by round 7; round 8 timed out at 270 s incomplete and is not
  used.  The weakening tautology `CpCqp` was derived at round 6
  (proof sequence of 8 formulas, replayed in Lean).  `Cpp`,
  Clavius `CCNppp`, contraposition `CCNpNqCqp`, `CpNNp`,
  `CNNpp`, syllogism and distribution targets did not appear in
  rounds up to 7.
* Countermodels: exhaustive over all 128 two-valued
  implication/negation/designated-set algebras — none validates
  the axiom, preserves modus ponens and refutes `Cpp`.
  Hill-climbing over three-valued algebras (60 restarts, 1,500
  steps each) reached best 6 axiom violations with one `Cpp`
  failure and no modus-ponens violation; no countermodel.  An
  earlier unoptimised countermodel run timed out at 100 s with
  no output and is not used.
No completeness proof and no refutation was found.

Proved Lean subcases, explicitly non-progress
(`SingleAxiomSubcases.lean`):
* `eval_subst`: evaluation commutes with substitution;
* `axiom_tautology`: the candidate axiom evaluates to `true`
  under every Boolean environment;
* `sound`: every derivable formula (axiom + substitution +
  modus ponens) is a tautology;
* `derivable_weakening`: `CpCqp` is derivable, by the explicit
  condensed-detachment derivation found by search, replayed
  step by step as substitution instances plus modus ponens;
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs47.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms [propext] for
`eval_subst`, `axiom_tautology`, `sound` and `main_subcase`,
and no axioms for `derivable_weakening`.  Early runs had
proof-script errors only (tautology case split not unfolding
evaluation, soundness induction not generalising the
environment, modus-ponens rewrite form) and one lake-not-on-PATH
invocation before checking, fixed with no statement change;
those runs' sorryAx is not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  No handoffs/reviews/
proof bodies were read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork); Musemath entry 442 QUEUED
behind 441.  Skip single-axiom-implication-negation-21 as a
fresh attempt without a stronger derivation search (round 8+ /
guided theorem proving) or finite-countermodel method.
