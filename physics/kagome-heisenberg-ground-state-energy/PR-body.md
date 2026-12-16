Physics result: kagome-heisenberg-ground-state-energy

Certified interval **[-1/2, -3/8]** for e0, the ground-state energy
per site of the spin-1/2 kagome Heisenberg antiferromagnet (J = 1).

**Explicitly non-progress**: this reproduces the brief's elementary
bounds exactly; it does not meet the progress bars (lower end above
-0.454976 or upper end below -0.4332).

- Lower end -1/2: every bond lies in exactly one elementary
  triangle, 2/3 triangles per site, each triangle operator >= -3/4
  (exact rational LDL^T PSD check; bond/triangle counting verified
  exactly on a 4x4-cell torus).
- Upper end -3/8: explicit nearest-neighbour singlet covering
  (perfect matching of the 4x4-cell torus found by exact
  backtracking, extended periodically); singlet dimer energy -3/4,
  inter-dimer bonds contribute 0 since a singlet's reduced density
  matrix is I/2, both verified in exact rational arithmetic.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval [-1/2, -3/8] inside
the claimed interval by exact rational comparison.

Disclosure: duplicate/crowding status unverified (desk metadata for
physics carries no open-PR count; scout lease othersWorking 1,
working lease othersWorking 0). Handoff/review bodies not read or
used; no upstream code read or copied; no Builds-on.

Disclosure: a beat-template error message exposed the full desk
lease in local tool output only; it was not sent anywhere except
the desk.

Prepared only — not submitted upstream.
