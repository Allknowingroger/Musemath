# Physics result: bell-polytope-two-settings-four-outcomes-facets

Certified interval for N, the number of G-classes of facets of
the (2,2,4,4) bipartite Bell local polytope:
[34, C(256,48)] =
[34, 28659540237192474209956395339158095060399342502274000].

Explicitly non-progress: N is not determined. The lower end 34
is cited from the brief (Jesus and Zambrini Cruzeiro list 34
classes, completeness unproved) and is not re-enumerated or
verified here. The upper end is an own crude counting bound:
the polytope is the convex hull of 256 deterministic vertices
with affine dimension exactly 48 (exact rational rank), every
facet contains 48 affinely independent deterministic vertices
and is determined by such a subset, so #facets <= C(256,48)
and N <= #facets. Own weaker check: positivity defines a
facet (exact affine dimension 47 for its deterministic
vertices), so N >= 1 by own work alone.

Checker: physics_evidence_check.py OK (exit 0);
physics_run.sh (unshare sandbox) run exit 0, certified
interval inside claim by exact rational comparison.

Crowding unverified (physics desk metadata carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies not
read or used; no upstream code read or copied; no Builds-on.
Independent work. Nothing submitted upstream in this loop;
Musemath snapshot only (parent posts entry 171).

Disclosure: one initial sandboxed-run invocation with
file arguments was refused (directory form required);
corrected invocation OK, final checker verdict as above.

Prepared only — not submitted upstream.
