import Mathlib.Tactic

/-!
# Erdos430.erdos_430.R1.H1.R1.H1.R1.H2 — FULL proof

Stated H2: eventually in `c`, for every `D ≤ 2c`,
`√D + 2 + √c / 32 ≤ 2√c`, and every `d` with
`√D < d ≤ √D + 2 + 2(√c / 32)` satisfies
`5d ≤ c` and `2d² < 2D + c` (natural square roots
and division).

This is proved in full, elementarily.  For
`c ≥ 10000`, put `s = √c ≥ 100` and `t = √D`.
From `t² ≤ D ≤ 2c < 2(s+1)²` one gets `2t ≤ 3s`
(otherwise `(3s+1)² ≤ (2t)²` forces `s² < 10s + 7`).
The first inequality and `5d ≤ c` then follow by
linear arithmetic using `32(√c/32) ≤ √c` and
`100s ≤ s² ≤ c`.  For the last, `d ≤ t + 2 + 2(s/32)`
gives `8d ≤ 8t + s`, hence
`64d² ≤ (8t+s)² = 64t² + 16ts + s² ≤ 64D + 25s²`,
so `128d² ≤ 128D + 50s² < 128D + 64c`.

Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
oeis-a057368 prime values of `n² + b²` searched
for primes `5000 < n < 30000`, `n % 8 = 5`, all
with a witness, worst first even `b = 82` at
`n = 13597`, no elementary proof;
Erdos287 unit-fraction step, hypotheses first
hold at `e = 8`, no elementary denominator
argument found; the rest definition-opaque or
research-level).  Crowding unverified (no
open-PR count in desk metadata).  Independent
work; handoffs/reviews/proof/PR bodies not read
or used.  Nothing submitted upstream (no fork);
queued in Musemath as entry 322 behind 321.
No `sorry`/`admit`/`native_decide`.
-/

namespace Erdos430H2

open Filter

/-- Full H2: the eventually-true square-root
inequalities, for all large `c` and `D ≤ 2c`. -/
theorem h2 : ∀ᶠ c : ℕ in atTop, ∀ D : ℕ, D ≤ 2 * c →
    D.sqrt + 2 + c.sqrt / 32 ≤ 2 * c.sqrt ∧
    ∀ d : ℕ, D.sqrt < d → d ≤ D.sqrt + 2 + 2 * (c.sqrt / 32) →
      5 * d ≤ c ∧ 2 * (d * d) < 2 * D + c := by
  filter_upwards [eventually_ge_atTop 10000] with c hc D hD
  set s := c.sqrt with hs_def
  set t := D.sqrt with ht_def
  have hs2 : s * s ≤ c := Nat.sqrt_le c
  have hslt : c < (s + 1) * (s + 1) := Nat.lt_succ_sqrt c
  have ht2 : t * t ≤ D := Nat.sqrt_le D
  have hs : 100 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hss : 100 * s ≤ s * s := Nat.mul_le_mul_right s hs
  have h2t : 2 * t ≤ 3 * s := by
    by_contra h
    have h : 3 * s < 2 * t := Nat.lt_of_not_ge h
    have hsq : (3 * s + 1) * (3 * s + 1) ≤ (2 * t) * (2 * t) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith [hsq, ht2, hD, hslt, hs, hss]
  have hu : 32 * (s / 32) ≤ s := Nat.mul_div_le s 32
  refine ⟨by omega, fun d _hd1 hd2 => ⟨?_, ?_⟩⟩
  · nlinarith [hd2, h2t, hu, hs, hs2, hss]
  · have h8 : 8 * d ≤ 8 * t + s := by omega
    have h8sq : (8 * d) * (8 * d) ≤ (8 * t + s) * (8 * t + s) :=
      Nat.mul_le_mul h8 h8
    have hts : 2 * (t * s) ≤ 3 * (s * s) := by
      have h := Nat.mul_le_mul_right s h2t
      nlinarith [h]
    nlinarith [h8sq, ht2, hs2, hts, hss, hs]

end Erdos430H2

#print axioms Erdos430H2.h2
