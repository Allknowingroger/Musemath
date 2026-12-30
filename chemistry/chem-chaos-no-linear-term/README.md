# chem-chaos-no-linear-term — non-progress subcases (entry 613)

Left to Solve chemistry iteration 23 (algebraic limit cycles / CRN
chaos cluster, user steer 2026-12-30). Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem
(whether a quadratic chemical system without linear terms can be
chaotic), which is untouched. Two-layer status caveat: a verified
Lean subcase is not a settlement of the posed chemistry problem,
and "proof accepted · statement being verified" elsewhere in the
cluster is not settled chemistry. Chaos-definition audit: no
definition of chaos from the brief was extracted; sensitive
dependence, Devaney chaos and a positive Lyapunov exponent are
different formal targets, and none is settled here.

Scouting: desk batch a dealt eight non-cluster problems (several
already done/dropped), all eight scout leases released ok=True;
field deals for the cluster returned nothing_matches. Explicit
lease attempts: chemical-m-curves-every-even-degree and
algebraic-limit-cycles-reversible-networks returned
already_solved (dropped as fresh targets);
four-reactions-two-limit-cycles-second-network and
chem-chaos-proof-cs9 returned not_available (File entries are
not handed out, checker not ready). Chosen
chem-chaos-no-linear-term from stored catalogue ID/title metadata
(known fields not printed this iteration), avoiding chem1--22
done/dropped. Explicit lease attempts for the chosen problem
returned unparseable/503 responses, no lease identifier saved
(leaseschem23.log), so no working lease, PLAN/result notes, or
release were possible. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 1 result, 0 exact matches; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 12 hits,
path/repo only, exact-ID paths being the upstream statement path
and a dossier mirror, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on main
by path metadata; Musemath-only regardless. Dropped crowded
cluster candidates on metadata only:
chem-chaos-seven-terms-all-factorable and
chem-chaos-no-positive-nonlinear-term (proof paths on upstream
main), chem-chaos-four-reactions-two-molecules (variant proof
paths on upstream main). No bodies/code/diffs/handoffs read or
used, no rate limit hit.

Deep search (`chaos23_search.py`, `chaos23b_search.py`): a
homogeneous quadratic system splits into a two-dimensional flow
on the unit sphere, `u' = F u - <u, F u> u`, plus radial growth,
which is the structural reason to doubt chaos; this reduction is
recorded, not a chaos verdict (no Poincare--Bendixson argument is
formalised). The first search version timed out at 280s with no
output and was replaced by a bounded version. Scaling check
residual about 7.6e-15. Random boundary-positive (mass-action
positive-invariance sign constraints) homogeneous quadratic
systems: 360 trials, only 14 bounded to T=16, 346 blew up, none
decayed to zero. Sphere flow for 80 random systems: late-time
directions near a fixed point in all 80, no limit-cycle-like
spread and nothing aperiodic. Euler-top shadow: conserved
differences drift about 1e-15 (an earlier misstated conserved
quantity was corrected; only the differences are claimed). No
chaotic example and no impossibility proof found.

Proved in `NoLinearTermSubcases.lean`: a homogeneous quadratic
field vanishes at zero and is even; equilibria form a cone and a
nonzero equilibrium is never isolated along its ray; scaling a
solution `gamma` to `t |-> lam • gamma (lam * t)` gives a
solution, and periodic solutions scale to periodic solutions with
scaled period, so periodic orbits are never isolated; Euler
identity `fderiv F x x = 2 • F x`, hence at an equilibrium the
Jacobian has `x` in its kernel (non-hyperbolic); radial quantity
`<x, F x>` scales cubically; the angular field
`F u - <u, F u> • u` is tangent to the unit sphere; the Euler-top
field is homogeneous quadratic with radial quantity
`(a+b+c) x0 x1 x2`; scalar shadow `x' = x^2` solution `1/(1-t)`
with finite-time blow-up; chaos-definition audit predicates
(sensitive dependence, Devaney-style chaos implies sensitivity);
monomial count six per equation, eighteen total; scale
arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem23.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for sixteen printed
theorems and none for `monomial_count` and `scale_window`. Early
run proof-script errors only (missing PiL2/Deriv submodule
imports, HasDerivAt instance-notation mismatches, a Nat-smul
`2 •` elaboration), fixed with no statement weakening, those
runs' sorryAx not claimed; lake by elan path from the main
snapshot.
Entry 613 QUEUED behind 612, no posting/card attempted; nothing
upstream. Next entry 614.
