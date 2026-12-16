# Physics result: diamond-lattice-ice-residual-entropy

Certified interval **[3/2, 201/100] = [1.5, 2.01]** for the
diamond-lattice ice configuration constant
`w = lim E(D_n)^{1/N_n}` (Eulerian orientations per vertex;
residual entropy per molecule `k_B ln w`).

**Explicitly non-progress**: the brief's progress bars are a lower
end above 1.5053744189 or an upper end below 1.52769873835; this
interval meets neither.

- Lower end 3/2: the brief's explicitly allowed Pauling bound,
  cited, not proved here.
- Upper end 201/100: own counting argument. Orientations are in
  bijection with spanning 2-regular subgraphs (edges oriented
  A → B across the bipartition); each decomposes into an ordered
  pair of disjoint perfect matchings; Bregman's permanent bound
  for 4- and then 3-regular bipartite graphs gives
  `E ≤ 24^{n/4} 6^{n/3}` (parts of size n = N/2), so
  `w ≤ 24^{1/8} 6^{1/6} ≈ 2.0057 < 201/100`, the last step an exact
  integer comparison verified in `run.py`, which also enumerates
  the counting step on K_{4,4}.

Checker: `physics_evidence_check.py` OK (exit 0);
`physics_run.sh` (unshare sandbox) run exit 0, certified interval
[3/2, 201/100] inside the claim by exact rational comparison.

Disclosure: desk metadata for physics carries no open-PR count, so
crowding is unverified; scout lease othersWorking 0, working lease
othersWorking 1. Handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Independent work,
honestly labelled non-progress.

Prepared only — not submitted upstream.
