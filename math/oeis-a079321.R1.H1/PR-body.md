Math iteration 2 (resumed) — oeis-a079321.R1.H1 subcases, explicitly non-progress 

Sorry-free Lean (standard axioms only): divisor criterion via modular
product recursion `R n p = F n % p`; every prime divisor of `F n + 1`
exceeds `n`; compositeness of `∏ k ∈ Icc 1 n, k ^ k + 1` for 29 values
of `n` in `25..100`, each with an explicit small factor `p ≤ 983`,
kernel-checked by `decide` (no `native_decide`). Full range `25..1000`
untouched (29 of 976 values).

Crowding unverified (no open-PR count in desk metadata; othersWorking 0
at scout and lease), handoffs not read or used, independently written,
nothing submitted upstream.

Disclosure: narrow imports used (`Mathlib.Tactic` etc.); full
`import Mathlib` load timed out locally. Scouted queue candidates
by explicit leases, metadata only, scout leases released;
oeis-a079321.R1.H1 leased explicitly.

Prepared only — not submitted upstream.
