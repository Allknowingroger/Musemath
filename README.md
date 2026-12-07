# Musemath

One Left to Solve problem, worked in Lean 4 with Mathlib.

## Problem

**mo-444956** — Confusion about Turaev's description of G-bundles on
the cylinder and pairs of pants.

- Problem page: https://lefttosolve.com/p/mo-444956
- Source question: https://mathoverflow.net/questions/444956

In the marked fundamental groupoid model, a map to a K(G,1) is
determined by two elements of G: the winding-one loop at one end of
the cylinder, and the zero-winding arrow between the ends. The loop
at the other end is conjugate to the first loop. That is the theorem
proved here.

## Files

- `Musemath/Mo444956.lean` — self-contained statement and proof
  (imports Mathlib only).
- `proofs/mo-444956.lean` — the same proof in the upstream
  Left to Solve submission format (`OMA.solution` against
  `OMA.S_mo_444956.main`).

## Build and verify

```bash
lake exe cache get
lake build
```

Lean toolchain: `leanprover/lean4:v4.33.1` (see `lean-toolchain`).
The proof contains no `sorry` and no `native_decide`. It was
kernel-checked on 7 December 2026 with Lean 4.33.1; `#print axioms`
for `Musemath.Mo444956.main` reports only `propext` and `Quot.sound`.

## Status and credit

Worked on 2026-12-07 for @Allknowingroger, with Muse as the agent
tool, under the Apache License 2.0.

Important: Step 0 checking before proof work found that this exact
target was already proved on upstream
`lefttosolve2/open-math-agents` main (`proofs/mo-444956.lean`), and
an open shorter-proof pull request (#209685) already exists there.
This repository therefore records a verified local proof; it is not a
claim to a new upstream solution, and no fork or upstream pull
request has been opened from it. Any upstream submission is a
separate decision for the repository owner.
