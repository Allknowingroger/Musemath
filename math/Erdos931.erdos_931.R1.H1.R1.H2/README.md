# Erdos931.erdos_931.R1.H1.R1.H2 — full proof

Stated H2: for all `k₁ k₂ n₁ n₂ : ℕ`, if
`3 ≤ k₂`, `k₂ ≤ k₁`, `n₁ + k₁ ≤ n₂`, and
`n₂ = 7 ∧ k₂ = 3 ∧ (n₁ + k₁ = 5 ∨ n₁ + k₁ = 6)`,
then the prime factors of
`∏ i ∈ Icc 1 k₁, (n₁ + i)` equal those of
`∏ j ∈ Icc 1 k₂, (n₂ + j)`, and the latter set
has card at most `3`.

This is a **full proof** of the exact stated H2
(genuine progress), chosen under the user's
2026-12-23 easy-problem steer. The hypotheses
leave only seven pairs `(n₁, k₁)` — `(2,3)`,
`(1,4)`, `(0,5)`, `(3,3)`, `(2,4)`, `(1,5)`,
`(0,6)` — against `(n₂, k₂) = (7, 3)`; each case
is checked by kernel computation
(`decide +kernel` disclosed), and the common
prime-factor set is `{2, 3, 5}`. Definitions are
standard (`Nat.primeFactors`).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~5s, checker-output-75.txt
in loop workspace), no
`sorry`/`admit`/`native_decide`. Axioms
[propext, Classical.choice, Quot.sound] for both
`h2` and `primeFactors_rhs`. Compile: first runs
proof-script errors only (`norm_num` closing
goals / plain `decide` not reducing
`primeFactors`), fixed with
`first | omega | decide +kernel`, no statement
change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 18).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as entry
263 behind 262.
