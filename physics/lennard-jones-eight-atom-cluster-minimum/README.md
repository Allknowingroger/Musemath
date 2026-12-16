# Lennard-Jones eight-atom cluster minimum — certified enclosure, non-progress

Interval: **E_8\* ∈ [-28, -19.821489]** (exact rational endpoints
`-28` and `-19821489/1000000`).

- Lower end: each of the 28 pair terms `4(t²−t)`, `t = r⁻⁶ > 0`,
  satisfies `4(t²−t) ≥ −1` since `4(t²−t)+1 = (2t−1)² ≥ 0`.
  Hence `E_8* ≥ −28` for every configuration.
- Upper end: energy of the explicit 8-point configuration in
  `run.py` (found by numerical optimisation in scratch, coordinates
  rounded to 6 decimal places), summed in exact rational
  (`Fraction`) arithmetic; the exact energy is ≤ −19.821489.

## Honest caveat — explicitly not progress

The brief's progress bar is a certified lower end above −19.8215.
The pair bound −28 is far below it, and the upper end merely
reproduces the putative minimum −19.821489 (Cambridge Cluster
Database, as cited in the brief) as an exactly enclosed energy of
an explicit configuration. Nothing here proves global optimality
or uniqueness.

Duplicate/crowding disclosure: crowding unverified (desk metadata
for physics carries no open-PR count; 8 candidate problems were
scouted by explicit lease, all othersWorking 0 except
regular-tetrahedra-packing with 1). Handoff/review bodies were not
read or used; no upstream code was read or copied. A beat response
head exposed a note id/handle fragment, unused. Prepared for
Musemath only — not submitted upstream.
