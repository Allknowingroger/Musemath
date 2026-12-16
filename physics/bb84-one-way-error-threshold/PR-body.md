# Physics result: bb84-one-way-error-threshold

Certified interval **[11/100, 14645/100000] = [0.11, 0.14645]**
for the BB84 one-way error threshold
`p* = sup{p : r(p) > 0}` as defined in the brief.

**Explicitly non-progress**: the brief records `p* ≥ 0.129379`
refereed (and an unreviewed checker-certified `p* ≥ 0.13011`),
far above the lower end here, and the upper end merely rounds up
the known `(2 − √2)/4 ≈ 0.1464466`.

- Lower end 11/100: hashing/Shor–Preskill argument in the brief's
  own rate definition — `V = X^n`, `U` trivial gives
  `r(q) ≥ H(X|E) − H(X|Y) ≥ 1 − 2h(p)` for every admissible `q`
  (entropic uncertainty relation plus conjugate-basis error rate
  `p`); `h(11/100) < 1/2` by the exact integer comparison
  `100^100 < 2^50 · 11^11 · 89^89` in `run.py`, so
  `r(11/100) > 0` and `p* ≥ 11/100`.
- Upper end 14645/100000: brief's known symmetric-extendibility
  bound `(2 − √2)/4` (Moroder–Curty–Lütkenhaus 2006), cited not
  proved, rounded up via `(14142/10000)^2 < 2`, checked exactly.

Checker: `physics_evidence_check.py` OK (exit 0);
`physics_run.sh` (unshare sandbox) run exit 0, certified interval
[11/100, 2929/20000] inside the claim by exact rational comparison
(2929/20000 = 14645/100000).

Disclosure: desk metadata for physics carries no open-PR count,
so crowding is unverified; scout and working leases othersWorking
0. Handoff/review bodies not read or used, no upstream code read
or copied, no Builds-on. Independent work, honestly labelled
non-progress.

Prepared only — not submitted upstream.
