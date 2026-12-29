# conjunctive-complement-closure — subcases (entry 447, non-progress)

Stated problem (CS, Lean-check): conjunctive grammars are
context-free grammars whose rules may be conjunctions
`A → α₁ & … & αₘ`, where `A` generates `w` when every `αᵢ`
generates `w` (least-fixed-point semantics).  For every conjunctive
grammar `G` over a finite alphabet, is there a conjunctive grammar
`H` with `L(H)` the complement of `L(G)`?  Open: Okhotin conjectures
no, with `{ww : w ∈ {a,b}*}` (whose complement is context-free) the
likely witness; whether `{ww}` is conjunctive is itself open;
linear conjunctive languages are closed under complement.  The Lean
file uses its own explicit definitions and is not claimed as a proof
of the posed target; complement closure in general is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29 after the usage
reset, usage 0% at dispatch, resets 5 Jan 18:18 GMT): scout 8
sequential desk batches a–h (approximation, distributed, quantum,
logic, geometry, learning, codes, algorithms; Lean-check), statement
lines only via allowlist extraction, lease IDs saved immediately
(leasescs52.log); 29 scout releases ok=True.  Several batches stopped
after two consecutive desk errors (held_elsewhere, or unparseable
JSONDecodeError responses — 7 such deals, no lease identifier saved
for those, counted against headroom and disclosed).  Structural
candidates (ATSP subtour factor two, LOCAL colouring below √Δ,
polycube unfolding, polygonizations, two-sided Simes, PAC DNF,
nonlinear codes, exact matching, triangle detection) were analysed
and released with no claim; dead ends incl. apn-permutation-dim8,
crooked-nonquadratic, binary-q-fano-plane and
path-query-determinacy-union-views avoided as chosen target.  Stored
catalogue then reused: g-frank-wolfe-constant and
anti-recurrence-automatic returned already_solved on explicit lease
attempt (no lease taken, disclosed);
conjunctive-complement-closure was leased explicitly, and
co-context-free-period-growth, leased in the same step, was released
ok=True unchosen.  othersWorking 0 throughout, crowding unverified.

Search (side probes, not formalised except the subcases below;
`conj52_search.py`, `conj52_search2.py`): random-restart
hill-climbing over small conjunctive grammars (3 nonterminals, 1–3
rules each, rules of 1–2 conjuncts of length ≤ 3 over `{a, b}`,
language computed by fixed-point iteration on words up to the length
bound), scoring symmetric difference with the target:
* target `{ww}` on words of length ≤ 8: best difference 22 in about
  39,700 grammar evaluations — a subset of `{ww}` missing 22 words
  (including `abab`, `baba`, `aabaab`), no extras.  One earlier run
  of this search was interrupted by a service restart with no output
  captured and was rerun shorter, disclosed.
* target the complement of `{ww}` on words of length ≤ 6: best
  difference 11 in about 6,300 evaluations — every non-`ww` word
  generated, plus exactly the 11 nonempty `ww` words as extras.
No grammar for `{ww}`, and no complement construction, was found.

Proved Lean subcases, explicitly non-progress
(`ConjunctiveSubcases.lean`), under own explicit definitions
(derivation by fuel stages, language as union over stages):
* `derives_mono_fuel`, `derives_mono_fuel_le`, `derives_mono_rules`,
  `lang_mono_rules`: derivation is monotone in fuel and rule set;
* `isConjunctive_union`, `isConjunctive_inter`: conjunctive
  languages are closed under union (new start, two rules) and
  intersection (new start, one rule with two conjuncts), via a
  disjoint-union grammar and nonterminal-renaming lemmas
  (`derives_mapNonterm`, `derives_sum_inl/inr`,
  `derives_extend_some`);
* `isConjunctive_of_finite`: every finite language is conjunctive
  (one rule per word);
* `isConjunctive_empty`, `isConjunctive_univ`: empty and full
  languages are conjunctive (full needs a finite alphabet), and
  `isConjunctive_compl_of_finite_compl`: complement closure holds
  whenever the complement is finite;
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs52.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms none for derives_mono_fuel /
derives_mono_rules, [propext, Quot.sound] for isConjunctive_union /
isConjunctive_inter, [propext, Classical.choice, Quot.sound] for
isConjunctive_of_finite / isConjunctive_univ / main_subcase.  Early
runs had proof-script errors only (fuel-induction hypothesis form,
membership-lemma implicit arguments, `Set.Finite` API form, simp
forms), fixed with no statement change; those runs' sorryAx is not
claimed.  `lake` was invoked by its elan path as it is not on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 447 QUEUED behind 446.  Skip
conjunctive-complement-closure as a fresh attempt without a new
method for `{ww}` or complement closure.
