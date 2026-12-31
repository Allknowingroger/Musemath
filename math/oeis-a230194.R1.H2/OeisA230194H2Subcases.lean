import Mathlib.Tactic

/-!
# oeis-a230194.R1.H2 subcases
# (explicitly non-progress)

Stated step: for all naturals `n`, if
`5 < n` and `1005 < n`, then there exist
positive naturals `x y z` with
`x + y + z = n` such that `6*x-1`,
`6*x+1`, `6*x-5`, `6*x+5`, `6*y-1`,
`6*y-5`, `6*y+5`, `6*(x+y)+5`, `6*z-1`,
`6*z-5` and `6*z+5` are all prime.

Genuine attempt (bounded, honest): desk
batch a (cap 8) returned `steps_paused`
on two consecutive deals, so dealing
stopped for the iteration; no leases
taken or released, no working lease or
notes. This candidate was chosen from
stored scout metadata (deal24h-4,
othersWorking 0, points 22), ID matched
character-for-character, avoiding maths
iterations 1-228, the early 83 entries
and recorded dead ends.
Outside Lean, a sieve check found such a
decomposition for every `n` with
`1005 < n <= 20005`, with no
counterexample. But the conclusion
requires prime constellations of the
forms `6x-5, 6x-1, 6x+1, 6x+5` and
`6y-5, 6y-1, 6y+5` in every large
range, a Dickson-type prime-constellation
assertion unavailable in Mathlib. No
general argument was found. Full step
untouched.

Result: the conclusion for
`1005 < n < 3006`, in eight chunks of
250 values of `n` by `interval_cases`,
each with an explicit witness triple
whose eleven prime values are certified
by `norm_num`; plus a witness criterion
and necessary conditions (any such
decomposition has `x, y, z >= 2`, hence
`n >= 6`). Explicitly non-progress.
-/

namespace OeisA230194

/-- Witness criterion: explicit positive
`x y z` summing to `n` with the eleven
prime values give the conclusion. -/
theorem criterion {n x y z : ℕ}
    (hsum : x + y + z = n)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : (6 * x - 1).Prime)
    (h2 : (6 * x + 1).Prime)
    (h3 : (6 * x - 5).Prime)
    (h4 : (6 * x + 5).Prime)
    (h5 : (6 * y - 1).Prime)
    (h6 : (6 * y - 5).Prime)
    (h7 : (6 * y + 5).Prime)
    (h8 : (6 * (x + y) + 5).Prime)
    (h9 : (6 * z - 1).Prime)
    (h10 : (6 * z - 5).Prime)
    (h11 : (6 * z + 5).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime :=
  ⟨x, y, z, hx, hy, hz, hsum, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Necessary conditions: in any such
decomposition `x, y, z >= 2` (since
`6*x-5`, `6*y-5`, `6*z-5` are prime,
hence at least 2), so `n >= 6`. -/
theorem necessary {n : ℕ}
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      0 < z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧
      (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧
      (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime) :
    6 ≤ n := by
  obtain ⟨x, y, z, -, -, -, hsum, -, -, h3,
    -, -, h6, -, -, -, h10, -⟩ := h
  have hx : 2 ≤ x := by
    have := h3.two_le; omega
  have hy : 2 ≤ y := by
    have := h6.two_le; omega
  have hz : 2 ≤ z := by
    have := h10.two_le; omega
  omega

theorem chunk1 {n : ℕ}
    (h1 : 1005 < n) (h2 : n < 1256) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨333, 424, 249, by norm_num⟩
  · exact ⟨182, 157, 668, by norm_num⟩
  · exact ⟨248, 368, 392, by norm_num⟩
  · exact ⟨333, 269, 407, by norm_num⟩
  · exact ⟨312, 249, 449, by norm_num⟩
  · exact ⟨238, 514, 259, by norm_num⟩
  · exact ⟨2, 407, 603, by norm_num⟩
  · exact ⟨333, 368, 312, by norm_num⟩
  · exact ⟨577, 399, 38, by norm_num⟩
  · exact ⟨217, 399, 399, by norm_num⟩
  · exact ⟨312, 392, 312, by norm_num⟩
  · exact ⟨182, 652, 183, by norm_num⟩
  · exact ⟨448, 493, 77, by norm_num⟩
  · exact ⟨333, 448, 238, by norm_num⟩
  · exact ⟨333, 448, 239, by norm_num⟩
  · exact ⟨238, 514, 269, by norm_num⟩
  · exact ⟨182, 392, 448, by norm_num⟩
  · exact ⟨312, 399, 312, by norm_num⟩
  · exact ⟨333, 424, 267, by norm_num⟩
  · exact ⟨448, 493, 84, by norm_num⟩
  · exact ⟨333, 269, 424, by norm_num⟩
  · exact ⟨147, 407, 473, by norm_num⟩
  · exact ⟨143, 493, 392, by norm_num⟩
  · exact ⟨182, 399, 448, by norm_num⟩
  · exact ⟨333, 448, 249, by norm_num⟩
  · exact ⟨18, 424, 589, by norm_num⟩
  · exact ⟨7, 392, 633, by norm_num⟩
  · exact ⟨217, 392, 424, by norm_num⟩
  · exact ⟨333, 333, 368, by norm_num⟩
  · exact ⟨143, 399, 493, by norm_num⟩
  · exact ⟨448, 74, 514, by norm_num⟩
  · exact ⟨312, 392, 333, by norm_num⟩
  · exact ⟨182, 407, 449, by norm_num⟩
  · exact ⟨448, 448, 143, by norm_num⟩
  · exact ⟨217, 399, 424, by norm_num⟩
  · exact ⟨448, 424, 169, by norm_num⟩
  · exact ⟨2, 407, 633, by norm_num⟩
  · exact ⟨448, 203, 392, by norm_num⟩
  · exact ⟨312, 399, 333, by norm_num⟩
  · exact ⟨147, 449, 449, by norm_num⟩
  · exact ⟨77, 392, 577, by norm_num⟩
  · exact ⟨182, 392, 473, by norm_num⟩
  · exact ⟨217, 424, 407, by norm_num⟩
  · exact ⟨448, 493, 108, by norm_num⟩
  · exact ⟨333, 269, 448, by norm_num⟩
  · exact ⟨333, 269, 449, by norm_num⟩
  · exact ⟨182, 267, 603, by norm_num⟩
  · exact ⟨448, 448, 157, by norm_num⟩
  · exact ⟨448, 424, 182, by norm_num⟩
  · exact ⟨448, 239, 368, by norm_num⟩
  · exact ⟨143, 399, 514, by norm_num⟩
  · exact ⟨217, 392, 448, by norm_num⟩
  · exact ⟨333, 333, 392, by norm_num⟩
  · exact ⟨448, 449, 162, by norm_num⟩
  · exact ⟨143, 424, 493, by norm_num⟩
  · exact ⟨448, 399, 214, by norm_num⟩
  · exact ⟨182, 407, 473, by norm_num⟩
  · exact ⟨577, 269, 217, by norm_num⟩
  · exact ⟨217, 399, 448, by norm_num⟩
  · exact ⟨333, 333, 399, by norm_num⟩
  · exact ⟨448, 449, 169, by norm_num⟩
  · exact ⟨182, 392, 493, by norm_num⟩
  · exact ⟨448, 473, 147, by norm_num⟩
  · exact ⟨333, 368, 368, by norm_num⟩
  · exact ⟨3, 399, 668, by norm_num⟩
  · exact ⟨3, 554, 514, by norm_num⟩
  · exact ⟨312, 392, 368, by norm_num⟩
  · exact ⟨333, 333, 407, by norm_num⟩
  · exact ⟨182, 399, 493, by norm_num⟩
  · exact ⟨448, 203, 424, by norm_num⟩
  · exact ⟨448, 74, 554, by norm_num⟩
  · exact ⟨52, 577, 448, by norm_num⟩
  · exact ⟨448, 448, 182, by norm_num⟩
  · exact ⟨312, 399, 368, by norm_num⟩
  · exact ⟨448, 449, 183, by norm_num⟩
  · exact ⟨143, 424, 514, by norm_num⟩
  · exact ⟨217, 392, 473, by norm_num⟩
  · exact ⟨448, 473, 162, by norm_num⟩
  · exact ⟨143, 493, 448, by norm_num⟩
  · exact ⟨448, 399, 238, by norm_num⟩
  · exact ⟨448, 239, 399, by norm_num⟩
  · exact ⟨77, 407, 603, by norm_num⟩
  · exact ⟨448, 493, 147, by norm_num⟩
  · exact ⟨217, 424, 448, by norm_num⟩
  · exact ⟨333, 333, 424, by norm_num⟩
  · exact ⟨38, 654, 399, by norm_num⟩
  · exact ⟨147, 577, 368, by norm_num⟩
  · exact ⟨333, 368, 392, by norm_num⟩
  · exact ⟨448, 239, 407, by norm_num⟩
  · exact ⟨448, 399, 248, by norm_num⟩
  · exact ⟨312, 392, 392, by norm_num⟩
  · exact ⟨182, 312, 603, by norm_num⟩
  · exact ⟨448, 493, 157, by norm_num⟩
  · exact ⟨448, 203, 448, by norm_num⟩
  · exact ⟨333, 368, 399, by norm_num⟩
  · exact ⟨182, 267, 652, by norm_num⟩
  · exact ⟨217, 392, 493, by norm_num⟩
  · exact ⟨312, 392, 399, by norm_num⟩
  · exact ⟨312, 424, 368, by norm_num⟩
  · exact ⟨143, 514, 448, by norm_num⟩
  · exact ⟨448, 399, 259, by norm_num⟩
  · exact ⟨17, 267, 823, by norm_num⟩
  · exact ⟨333, 368, 407, by norm_num⟩
  · exact ⟨143, 473, 493, by norm_num⟩
  · exact ⟨312, 399, 399, by norm_num⟩
  · exact ⟨312, 392, 407, by norm_num⟩
  · exact ⟨2, 312, 798, by norm_num⟩
  · exact ⟨448, 448, 217, by norm_num⟩
  · exact ⟨333, 333, 448, by norm_num⟩
  · exact ⟨217, 449, 449, by norm_num⟩
  · exact ⟨448, 399, 269, by norm_num⟩
  · exact ⟨77, 407, 633, by norm_num⟩
  · exact ⟨312, 399, 407, by norm_num⟩
  · exact ⟨143, 399, 577, by norm_num⟩
  · exact ⟨448, 424, 248, by norm_num⟩
  · exact ⟨448, 424, 249, by norm_num⟩
  · exact ⟨52, 577, 493, by norm_num⟩
  · exact ⟨238, 493, 392, by norm_num⟩
  · exact ⟨333, 399, 392, by norm_num⟩
  · exact ⟨333, 368, 424, by norm_num⟩
  · exact ⟨577, 157, 392, by norm_num⟩
  · exact ⟨77, 577, 473, by norm_num⟩
  · exact ⟨312, 392, 424, by norm_num⟩
  · exact ⟨143, 493, 493, by norm_num⟩
  · exact ⟨238, 493, 399, by norm_num⟩
  · exact ⟨333, 399, 399, by norm_num⟩
  · exact ⟨147, 652, 333, by norm_num⟩
  · exact ⟨248, 493, 392, by norm_num⟩
  · exact ⟨448, 448, 238, by norm_num⟩
  · exact ⟨312, 399, 424, by norm_num⟩
  · exact ⟨238, 449, 449, by norm_num⟩
  · exact ⟨77, 392, 668, by norm_num⟩
  · exact ⟨448, 473, 217, by norm_num⟩
  · exact ⟨333, 399, 407, by norm_num⟩
  · exact ⟨248, 493, 399, by norm_num⟩
  · exact ⟨448, 424, 269, by norm_num⟩
  · exact ⟨17, 652, 473, by norm_num⟩
  · exact ⟨312, 424, 407, by norm_num⟩
  · exact ⟨448, 448, 248, by norm_num⟩
  · exact ⟨448, 448, 249, by norm_num⟩
  · exact ⟨448, 449, 249, by norm_num⟩
  · exact ⟨77, 577, 493, by norm_num⟩
  · exact ⟨248, 493, 407, by norm_num⟩
  · exact ⟨333, 424, 392, by norm_num⟩
  · exact ⟨333, 368, 449, by norm_num⟩
  · exact ⟨238, 514, 399, by norm_num⟩
  · exact ⟨312, 392, 448, by norm_num⟩
  · exact ⟨312, 392, 449, by norm_num⟩
  · exact ⟨52, 654, 448, by norm_num⟩
  · exact ⟨448, 448, 259, by norm_num⟩
  · exact ⟨333, 399, 424, by norm_num⟩
  · exact ⟨147, 407, 603, by norm_num⟩
  · exact ⟨448, 493, 217, by norm_num⟩
  · exact ⟨312, 399, 448, by norm_num⟩
  · exact ⟨312, 424, 424, by norm_num⟩
  · exact ⟨248, 654, 259, by norm_num⟩
  · exact ⟨17, 652, 493, by norm_num⟩
  · exact ⟨448, 448, 267, by norm_num⟩
  · exact ⟨333, 424, 407, by norm_num⟩
  · exact ⟨448, 448, 269, by norm_num⟩
  · exact ⟨448, 449, 269, by norm_num⟩
  · exact ⟨147, 652, 368, by norm_num⟩
  · exact ⟨77, 577, 514, by norm_num⟩
  · exact ⟨448, 473, 248, by norm_num⟩
  · exact ⟨448, 473, 249, by norm_num⟩
  · exact ⟨143, 514, 514, by norm_num⟩
  · exact ⟨147, 577, 448, by norm_num⟩
  · exact ⟨333, 448, 392, by norm_num⟩
  · exact ⟨333, 368, 473, by norm_num⟩
  · exact ⟨577, 514, 84, by norm_num⟩
  · exact ⟨238, 514, 424, by norm_num⟩
  · exact ⟨312, 392, 473, by norm_num⟩
  · exact ⟨182, 407, 589, by norm_num⟩
  · exact ⟨238, 493, 448, by norm_num⟩
  · exact ⟨333, 399, 448, by norm_num⟩
  · exact ⟨333, 424, 424, by norm_num⟩
  · exact ⟨577, 157, 448, by norm_num⟩
  · exact ⟨52, 577, 554, by norm_num⟩
  · exact ⟨312, 424, 448, by norm_num⟩
  · exact ⟨312, 424, 449, by norm_num⟩
  · exact ⟨217, 392, 577, by norm_num⟩
  · exact ⟨147, 407, 633, by norm_num⟩
  · exact ⟨333, 448, 407, by norm_num⟩
  · exact ⟨248, 493, 448, by norm_num⟩
  · exact ⟨448, 473, 269, by norm_num⟩
  · exact ⟨333, 269, 589, by norm_num⟩
  · exact ⟨182, 407, 603, by norm_num⟩
  · exact ⟨143, 473, 577, by norm_num⟩
  · exact ⟨333, 368, 493, by norm_num⟩
  · exact ⟨217, 424, 554, by norm_num⟩
  · exact ⟨143, 399, 654, by norm_num⟩
  · exact ⟨312, 392, 493, by norm_num⟩
  · exact ⟨577, 214, 407, by norm_num⟩
  · exact ⟨577, 514, 108, by norm_num⟩
  · exact ⟨448, 493, 259, by norm_num⟩
  · exact ⟨238, 449, 514, by norm_num⟩
  · exact ⟨182, 652, 368, by norm_num⟩
  · exact ⟨143, 668, 392, by norm_num⟩
  · exact ⟨238, 473, 493, by norm_num⟩
  · exact ⟨333, 424, 448, by norm_num⟩
  · exact ⟨333, 424, 449, by norm_num⟩
  · exact ⟨577, 157, 473, by norm_num⟩
  · exact ⟨448, 448, 312, by norm_num⟩
  · exact ⟨448, 449, 312, by norm_num⟩
  · exact ⟨448, 493, 269, by norm_num⟩
  · exact ⟨143, 514, 554, by norm_num⟩
  · exact ⟨217, 392, 603, by norm_num⟩
  · exact ⟨143, 493, 577, by norm_num⟩
  · exact ⟨248, 493, 473, by norm_num⟩
  · exact ⟨448, 399, 368, by norm_num⟩
  · exact ⟨38, 589, 589, by norm_num⟩
  · exact ⟨147, 577, 493, by norm_num⟩
  · exact ⟨312, 392, 514, by norm_num⟩
  · exact ⟨577, 169, 473, by norm_num⟩
  · exact ⟨217, 449, 554, by norm_num⟩
  · exact ⟨143, 424, 654, by norm_num⟩
  · exact ⟨182, 407, 633, by norm_num⟩
  · exact ⟨17, 652, 554, by norm_num⟩
  · exact ⟨238, 493, 493, by norm_num⟩
  · exact ⟨333, 399, 493, by norm_num⟩
  · exact ⟨248, 554, 424, by norm_num⟩
  · exact ⟨577, 157, 493, by norm_num⟩
  · exact ⟨448, 203, 577, by norm_num⟩
  · exact ⟨333, 448, 448, by norm_num⟩
  · exact ⟨333, 448, 449, by norm_num⟩
  · exact ⟨77, 577, 577, by norm_num⟩
  · exact ⟨52, 577, 603, by norm_num⟩
  · exact ⟨448, 473, 312, by norm_num⟩
  · exact ⟨248, 493, 493, by norm_num⟩
  · exact ⟨577, 259, 399, by norm_num⟩
  · exact ⟨333, 654, 249, by norm_num⟩
  · exact ⟨312, 742, 183, by norm_num⟩
  · exact ⟨147, 577, 514, by norm_num⟩
  · exact ⟨448, 399, 392, by norm_num⟩
  · exact ⟨448, 424, 368, by norm_num⟩
  · exact ⟨238, 449, 554, by norm_num⟩
  · exact ⟨217, 392, 633, by norm_num⟩
  · exact ⟨217, 449, 577, by norm_num⟩
  · exact ⟨577, 554, 113, by norm_num⟩
  · exact ⟨217, 514, 514, by norm_num⟩
  · exact ⟨448, 399, 399, by norm_num⟩
  · exact ⟨147, 652, 448, by norm_num⟩
  · exact ⟨577, 157, 514, by norm_num⟩
  · exact ⟨577, 424, 248, by norm_num⟩
  · exact ⟨333, 424, 493, by norm_num⟩
  · exact ⟨248, 554, 449, by norm_num⟩
  · exact ⟨2, 1247, 3, by norm_num⟩
  · exact ⟨448, 493, 312, by norm_num⟩
  · exact ⟨448, 399, 407, by norm_num⟩
  · exact ⟨248, 493, 514, by norm_num⟩

theorem chunk2 {n : ℕ}
    (h1 : 1255 < n) (h2 : n < 1506) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨333, 269, 654, by norm_num⟩
  · exact ⟨77, 577, 603, by norm_num⟩
  · exact ⟨312, 392, 554, by norm_num⟩
  · exact ⟨143, 668, 448, by norm_num⟩
  · exact ⟨577, 169, 514, by norm_num⟩
  · exact ⟨217, 392, 652, by norm_num⟩
  · exact ⟨52, 577, 633, by norm_num⟩
  · exact ⟨238, 633, 392, by norm_num⟩
  · exact ⟨448, 424, 392, by norm_num⟩
  · exact ⟨448, 449, 368, by norm_num⟩
  · exact ⟨238, 514, 514, by norm_num⟩
  · exact ⟨77, 742, 448, by norm_num⟩
  · exact ⟨577, 424, 267, by norm_num⟩
  · exact ⟨77, 589, 603, by norm_num⟩
  · exact ⟨577, 269, 424, by norm_num⟩
  · exact ⟨448, 399, 424, by norm_num⟩
  · exact ⟨17, 652, 603, by norm_num⟩
  · exact ⟨577, 514, 182, by norm_num⟩
  · exact ⟨333, 448, 493, by norm_num⟩
  · exact ⟨248, 554, 473, by norm_num⟩
  · exact ⟨238, 449, 589, by norm_num⟩
  · exact ⟨217, 392, 668, by norm_num⟩
  · exact ⟨147, 554, 577, by norm_num⟩
  · exact ⟨448, 424, 407, by norm_num⟩
  · exact ⟨448, 689, 143, by norm_num⟩
  · exact ⟨312, 392, 577, by norm_num⟩
  · exact ⟨182, 652, 448, by norm_num⟩
  · exact ⟨182, 652, 449, by norm_num⟩
  · exact ⟨577, 214, 493, by norm_num⟩
  · exact ⟨217, 514, 554, by norm_num⟩
  · exact ⟨333, 399, 554, by norm_num⟩
  · exact ⟨77, 577, 633, by norm_num⟩
  · exact ⟨448, 448, 392, by norm_num⟩
  · exact ⟨448, 449, 392, by norm_num⟩
  · exact ⟨182, 554, 554, by norm_num⟩
  · exact ⟨333, 269, 689, by norm_num⟩
  · exact ⟨147, 652, 493, by norm_num⟩
  · exact ⟨577, 554, 162, by norm_num⟩
  · exact ⟨577, 269, 448, by norm_num⟩
  · exact ⟨448, 399, 448, by norm_num⟩
  · exact ⟨448, 424, 424, by norm_num⟩
  · exact ⟨52, 577, 668, by norm_num⟩
  · exact ⟨448, 633, 217, by norm_num⟩
  · exact ⟨448, 603, 248, by norm_num⟩
  · exact ⟨577, 169, 554, by norm_num⟩
  · exact ⟨147, 577, 577, by norm_num⟩
  · exact ⟨17, 652, 633, by norm_num⟩
  · exact ⟨448, 448, 407, by norm_num⟩
  · exact ⟨448, 449, 407, by norm_num⟩
  · exact ⟨577, 214, 514, by norm_num⟩
  · exact ⟨238, 514, 554, by norm_num⟩
  · exact ⟨312, 392, 603, by norm_num⟩
  · exact ⟨217, 514, 577, by norm_num⟩
  · exact ⟨448, 493, 368, by norm_num⟩
  · exact ⟨448, 603, 259, by norm_num⟩
  · exact ⟨333, 424, 554, by norm_num⟩
  · exact ⟨77, 742, 493, by norm_num⟩
  · exact ⟨448, 473, 392, by norm_num⟩
  · exact ⟨577, 554, 183, by norm_num⟩
  · exact ⟨248, 668, 399, by norm_num⟩
  · exact ⟨248, 554, 514, by norm_num⟩
  · exact ⟨182, 312, 823, by norm_num⟩
  · exact ⟨248, 493, 577, by norm_num⟩
  · exact ⟨577, 269, 473, by norm_num⟩
  · exact ⟨448, 424, 448, by norm_num⟩
  · exact ⟨448, 424, 449, by norm_num⟩
  · exact ⟨2, 652, 668, by norm_num⟩
  · exact ⟨577, 169, 577, by norm_num⟩
  · exact ⟨333, 753, 238, by norm_num⟩
  · exact ⟨147, 589, 589, by norm_num⟩
  · exact ⟨248, 654, 424, by norm_num⟩
  · exact ⟨147, 577, 603, by norm_num⟩
  · exact ⟨448, 473, 407, by norm_num⟩
  · exact ⟨238, 514, 577, by norm_num⟩
  · exact ⟨577, 514, 239, by norm_num⟩
  · exact ⟨182, 407, 742, by norm_num⟩
  · exact ⟨77, 1247, 8, by norm_num⟩
  · exact ⟨448, 493, 392, by norm_num⟩
  · exact ⟨333, 424, 577, by norm_num⟩
  · exact ⟨333, 448, 554, by norm_num⟩
  · exact ⟨577, 742, 17, by norm_num⟩
  · exact ⟨577, 157, 603, by norm_num⟩
  · exact ⟨7, 589, 742, by norm_num⟩
  · exact ⟨577, 269, 493, by norm_num⟩
  · exact ⟨448, 399, 493, by norm_num⟩
  · exact ⟨238, 514, 589, by norm_num⟩
  · exact ⟨182, 407, 753, by norm_num⟩
  · exact ⟨2, 652, 689, by norm_num⟩
  · exact ⟨448, 448, 448, by norm_num⟩
  · exact ⟨448, 448, 449, by norm_num⟩
  · exact ⟨448, 449, 449, by norm_num⟩
  · exact ⟨577, 742, 28, by norm_num⟩
  · exact ⟨448, 493, 407, by norm_num⟩
  · exact ⟨577, 589, 183, by norm_num⟩
  · exact ⟨577, 259, 514, by norm_num⟩
  · exact ⟨143, 654, 554, by norm_num⟩
  · exact ⟨147, 407, 798, by norm_num⟩
  · exact ⟨147, 554, 652, by norm_num⟩
  · exact ⟨238, 668, 448, by norm_num⟩
  · exact ⟨238, 514, 603, by norm_num⟩
  · exact ⟨248, 554, 554, by norm_num⟩
  · exact ⟨147, 577, 633, by norm_num⟩
  · exact ⟨333, 448, 577, by norm_num⟩
  · exact ⟨753, 214, 392, by norm_num⟩
  · exact ⟨577, 269, 514, by norm_num⟩
  · exact ⟨333, 514, 514, by norm_num⟩
  · exact ⟨217, 392, 753, by norm_num⟩
  · exact ⟨448, 603, 312, by norm_num⟩
  · exact ⟨217, 514, 633, by norm_num⟩
  · exact ⟨448, 424, 493, by norm_num⟩
  · exact ⟨312, 742, 312, by norm_num⟩
  · exact ⟨577, 157, 633, by norm_num⟩
  · exact ⟨577, 214, 577, by norm_num⟩
  · exact ⟨448, 448, 473, by norm_num⟩
  · exact ⟨448, 449, 473, by norm_num⟩
  · exact ⟨52, 577, 742, by norm_num⟩
  · exact ⟨52, 652, 668, by norm_num⟩
  · exact ⟨333, 633, 407, by norm_num⟩
  · exact ⟨248, 493, 633, by norm_num⟩
  · exact ⟨577, 399, 399, by norm_num⟩
  · exact ⟨147, 577, 652, by norm_num⟩
  · exact ⟨147, 407, 823, by norm_num⟩
  · exact ⟨147, 577, 654, by norm_num⟩
  · exact ⟨248, 554, 577, by norm_num⟩
  · exact ⟨577, 554, 249, by norm_num⟩
  · exact ⟨238, 589, 554, by norm_num⟩
  · exact ⟨52, 577, 753, by norm_num⟩
  · exact ⟨577, 399, 407, by norm_num⟩
  · exact ⟨333, 448, 603, by norm_num⟩
  · exact ⟨238, 514, 633, by norm_num⟩
  · exact ⟨448, 424, 514, by norm_num⟩
  · exact ⟨312, 742, 333, by norm_num⟩
  · exact ⟨147, 589, 652, by norm_num⟩
  · exact ⟨448, 448, 493, by norm_num⟩
  · exact ⟨448, 449, 493, by norm_num⟩
  · exact ⟨248, 554, 589, by norm_num⟩
  · exact ⟨147, 577, 668, by norm_num⟩
  · exact ⟨577, 424, 392, by norm_num⟩
  · exact ⟨448, 473, 473, by norm_num⟩
  · exact ⟨238, 603, 554, by norm_num⟩
  · exact ⟨448, 689, 259, by norm_num⟩
  · exact ⟨182, 392, 823, by norm_num⟩
  · exact ⟨577, 554, 267, by norm_num⟩
  · exact ⟨77, 654, 668, by norm_num⟩
  · exact ⟨577, 269, 554, by norm_num⟩
  · exact ⟨333, 514, 554, by norm_num⟩
  · exact ⟨147, 652, 603, by norm_num⟩
  · exact ⟨577, 514, 312, by norm_num⟩
  · exact ⟨238, 589, 577, by norm_num⟩
  · exact ⟨577, 589, 239, by norm_num⟩
  · exact ⟨238, 514, 654, by norm_num⟩
  · exact ⟨2, 652, 753, by norm_num⟩
  · exact ⟨577, 424, 407, by norm_num⟩
  · exact ⟨333, 424, 652, by norm_num⟩
  · exact ⟨448, 448, 514, by norm_num⟩
  · exact ⟨448, 449, 514, by norm_num⟩
  · exact ⟨182, 407, 823, by norm_num⟩
  · exact ⟨577, 259, 577, by norm_num⟩
  · exact ⟨448, 473, 493, by norm_num⟩
  · exact ⟨577, 589, 249, by norm_num⟩
  · exact ⟨238, 589, 589, by norm_num⟩
  · exact ⟨2, 942, 473, by norm_num⟩
  · exact ⟨238, 603, 577, by norm_num⟩
  · exact ⟨448, 603, 368, by norm_num⟩
  · exact ⟨238, 514, 668, by norm_num⟩
  · exact ⟨143, 589, 689, by norm_num⟩
  · exact ⟨77, 742, 603, by norm_num⟩
  · exact ⟨577, 269, 577, by norm_num⟩
  · exact ⟨333, 514, 577, by norm_num⟩
  · exact ⟨577, 399, 449, by norm_num⟩
  · exact ⟨448, 424, 554, by norm_num⟩
  · exact ⟨577, 742, 108, by norm_num⟩
  · exact ⟨448, 668, 312, by norm_num⟩
  · exact ⟨238, 449, 742, by norm_num⟩
  · exact ⟨238, 589, 603, by norm_num⟩
  · exact ⟨3, 654, 774, by norm_num⟩
  · exact ⟨147, 652, 633, by norm_num⟩
  · exact ⟨577, 589, 267, by norm_num⟩
  · exact ⟨448, 493, 493, by norm_num⟩
  · exact ⟨448, 473, 514, by norm_num⟩
  · exact ⟨333, 514, 589, by norm_num⟩
  · exact ⟨182, 652, 603, by norm_num⟩
  · exact ⟨753, 108, 577, by norm_num⟩
  · exact ⟨577, 259, 603, by norm_num⟩
  · exact ⟨238, 449, 753, by norm_num⟩
  · exact ⟨238, 514, 689, by norm_num⟩
  · exact ⟨942, 392, 108, by norm_num⟩
  · exact ⟨577, 554, 312, by norm_num⟩
  · exact ⟨238, 603, 603, by norm_num⟩
  · exact ⟨577, 214, 654, by norm_num⟩
  · exact ⟨333, 424, 689, by norm_num⟩
  · exact ⟨872, 392, 183, by norm_num⟩
  · exact ⟨238, 633, 577, by norm_num⟩
  · exact ⟨448, 424, 577, by norm_num⟩
  · exact ⟨448, 448, 554, by norm_num⟩
  · exact ⟨448, 449, 554, by norm_num⟩
  · exact ⟨77, 742, 633, by norm_num⟩
  · exact ⟨147, 652, 654, by norm_num⟩
  · exact ⟨248, 554, 652, by norm_num⟩
  · exact ⟨448, 493, 514, by norm_num⟩
  · exact ⟨248, 554, 654, by norm_num⟩
  · exact ⟨52, 652, 753, by norm_num⟩
  · exact ⟨448, 603, 407, by norm_num⟩
  · exact ⟨577, 514, 368, by norm_num⟩
  · exact ⟨238, 589, 633, by norm_num⟩
  · exact ⟨448, 424, 589, by norm_num⟩
  · exact ⟨577, 742, 143, by norm_num⟩
  · exact ⟨143, 668, 652, by norm_num⟩
  · exact ⟨577, 554, 333, by norm_num⟩
  · exact ⟨143, 654, 668, by norm_num⟩
  · exact ⟨147, 577, 742, by norm_num⟩
  · exact ⟨182, 652, 633, by norm_num⟩
  · exact ⟨448, 753, 267, by norm_num⟩
  · exact ⟨577, 399, 493, by norm_num⟩
  · exact ⟨248, 554, 668, by norm_num⟩
  · exact ⟨77, 742, 652, by norm_num⟩
  · exact ⟨2, 977, 493, by norm_num⟩
  · exact ⟨448, 448, 577, by norm_num⟩
  · exact ⟨448, 449, 577, by norm_num⟩
  · exact ⟨448, 473, 554, by norm_num⟩
  · exact ⟨577, 157, 742, by norm_num⟩
  · exact ⟨147, 577, 753, by norm_num⟩
  · exact ⟨577, 589, 312, by norm_num⟩
  · exact ⟨577, 269, 633, by norm_num⟩
  · exact ⟨333, 514, 633, by norm_num⟩
  · exact ⟨238, 589, 654, by norm_num⟩
  · exact ⟨2, 847, 633, by norm_num⟩
  · exact ⟨577, 514, 392, by norm_num⟩
  · exact ⟨448, 668, 368, by norm_num⟩
  · exact ⟨448, 448, 589, by norm_num⟩
  · exact ⟨448, 449, 589, by norm_num⟩
  · exact ⟨77, 742, 668, by norm_num⟩
  · exact ⟨448, 633, 407, by norm_num⟩
  · exact ⟨147, 589, 753, by norm_num⟩
  · exact ⟨577, 399, 514, by norm_num⟩
  · exact ⟨248, 654, 589, by norm_num⟩
  · exact ⟨17, 652, 823, by norm_num⟩
  · exact ⟨238, 603, 652, by norm_num⟩
  · exact ⟨577, 424, 493, by norm_num⟩
  · exact ⟨448, 493, 554, by norm_num⟩
  · exact ⟨798, 249, 449, by norm_num⟩
  · exact ⟨17, 847, 633, by norm_num⟩
  · exact ⟨448, 473, 577, by norm_num⟩
  · exact ⟨577, 554, 368, by norm_num⟩
  · exact ⟨448, 449, 603, by norm_num⟩
  · exact ⟨333, 514, 654, by norm_num⟩
  · exact ⟨182, 652, 668, by norm_num⟩
  · exact ⟨312, 742, 449, by norm_num⟩
  · exact ⟨238, 633, 633, by norm_num⟩
  · exact ⟨448, 424, 633, by norm_num⟩

theorem chunk3 {n : ℕ}
    (h1 : 1505 < n) (h2 : n < 1756) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨753, 514, 239, by norm_num⟩
  · exact ⟨77, 1247, 183, by norm_num⟩
  · exact ⟨448, 668, 392, by norm_num⟩
  · exact ⟨238, 603, 668, by norm_num⟩
  · exact ⟨448, 473, 589, by norm_num⟩
  · exact ⟨798, 59, 654, by norm_num⟩
  · exact ⟨217, 847, 448, by norm_num⟩
  · exact ⟨448, 753, 312, by norm_num⟩
  · exact ⟨577, 269, 668, by norm_num⟩
  · exact ⟨577, 424, 514, by norm_num⟩
  · exact ⟨238, 589, 689, by norm_num⟩
  · exact ⟨2, 847, 668, by norm_num⟩
  · exact ⟨448, 493, 577, by norm_num⟩
  · exact ⟨248, 668, 603, by norm_num⟩
  · exact ⟨333, 633, 554, by norm_num⟩
  · exact ⟨753, 214, 554, by norm_num⟩
  · exact ⟨577, 742, 203, by norm_num⟩
  · exact ⟨577, 554, 392, by norm_num⟩
  · exact ⟨448, 473, 603, by norm_num⟩
  · exact ⟨217, 654, 654, by norm_num⟩
  · exact ⟨448, 424, 654, by norm_num⟩
  · exact ⟨312, 742, 473, by norm_num⟩
  · exact ⟨753, 753, 22, by norm_num⟩
  · exact ⟨448, 448, 633, by norm_num⟩
  · exact ⟨577, 399, 554, by norm_num⟩
  · exact ⟨333, 424, 774, by norm_num⟩
  · exact ⟨577, 157, 798, by norm_num⟩
  · exact ⟨577, 214, 742, by norm_num⟩
  · exact ⟨577, 589, 368, by norm_num⟩
  · exact ⟨248, 654, 633, by norm_num⟩
  · exact ⟨333, 514, 689, by norm_num⟩
  · exact ⟨217, 847, 473, by norm_num⟩
  · exact ⟨577, 554, 407, by norm_num⟩
  · exact ⟨577, 514, 448, by norm_num⟩
  · exact ⟨577, 514, 449, by norm_num⟩
  · exact ⟨333, 654, 554, by norm_num⟩
  · exact ⟨7, 162, 1373, by norm_num⟩
  · exact ⟨333, 633, 577, by norm_num⟩
  · exact ⟨448, 493, 603, by norm_num⟩
  · exact ⟨753, 203, 589, by norm_num⟩
  · exact ⟨798, 59, 689, by norm_num⟩
  · exact ⟨312, 742, 493, by norm_num⟩
  · exact ⟨448, 448, 652, by norm_num⟩
  · exact ⟨448, 449, 652, by norm_num⟩
  · exact ⟨448, 448, 654, by norm_num⟩
  · exact ⟨448, 449, 654, by norm_num⟩
  · exact ⟨147, 652, 753, by norm_num⟩
  · exact ⟨577, 399, 577, by norm_num⟩
  · exact ⟨448, 473, 633, by norm_num⟩
  · exact ⟨577, 424, 554, by norm_num⟩
  · exact ⟨248, 654, 654, by norm_num⟩
  · exact ⟨577, 742, 238, by norm_num⟩
  · exact ⟨577, 589, 392, by norm_num⟩
  · exact ⟨333, 753, 473, by norm_num⟩
  · exact ⟨238, 668, 654, by norm_num⟩
  · exact ⟨448, 424, 689, by norm_num⟩
  · exact ⟨577, 872, 113, by norm_num⟩
  · exact ⟨798, 113, 652, by norm_num⟩
  · exact ⟨577, 514, 473, by norm_num⟩
  · exact ⟨577, 399, 589, by norm_num⟩
  · exact ⟨798, 554, 214, by norm_num⟩
  · exact ⟨577, 742, 248, by norm_num⟩
  · exact ⟨248, 668, 652, by norm_num⟩
  · exact ⟨333, 633, 603, by norm_num⟩
  · exact ⟨248, 654, 668, by norm_num⟩
  · exact ⟨143, 654, 774, by norm_num⟩
  · exact ⟨77, 742, 753, by norm_num⟩
  · exact ⟨577, 589, 407, by norm_num⟩
  · exact ⟨448, 493, 633, by norm_num⟩
  · exact ⟨448, 473, 654, by norm_num⟩
  · exact ⟨333, 654, 589, by norm_num⟩
  · exact ⟨2, 942, 633, by norm_num⟩
  · exact ⟨577, 424, 577, by norm_num⟩
  · exact ⟨577, 554, 448, by norm_num⟩
  · exact ⟨577, 554, 449, by norm_num⟩
  · exact ⟨798, 514, 269, by norm_num⟩
  · exact ⟨942, 392, 248, by norm_num⟩
  · exact ⟨238, 603, 742, by norm_num⟩
  · exact ⟨577, 514, 493, by norm_num⟩
  · exact ⟨448, 448, 689, by norm_num⟩
  · exact ⟨448, 449, 689, by norm_num⟩
  · exact ⟨182, 652, 753, by norm_num⟩
  · exact ⟨577, 269, 742, by norm_num⟩
  · exact ⟨448, 473, 668, by norm_num⟩
  · exact ⟨577, 424, 589, by norm_num⟩
  · exact ⟨248, 654, 689, by norm_num⟩
  · exact ⟨577, 872, 143, by norm_num⟩
  · exact ⟨448, 493, 652, by norm_num⟩
  · exact ⟨238, 603, 753, by norm_num⟩
  · exact ⟨448, 633, 514, by norm_num⟩
  · exact ⟨798, 399, 399, by norm_num⟩
  · exact ⟨147, 652, 798, by norm_num⟩
  · exact ⟨147, 652, 799, by norm_num⟩
  · exact ⟨333, 633, 633, by norm_num⟩
  · exact ⟨333, 514, 753, by norm_num⟩
  · exact ⟨753, 399, 449, by norm_num⟩
  · exact ⟨2, 847, 753, by norm_num⟩
  · exact ⟨753, 108, 742, by norm_num⟩
  · exact ⟨577, 554, 473, by norm_num⟩
  · exact ⟨577, 514, 514, by norm_num⟩
  · exact ⟨143, 774, 689, by norm_num⟩
  · exact ⟨312, 847, 448, by norm_num⟩
  · exact ⟨312, 742, 554, by norm_num⟩
  · exact ⟨577, 399, 633, by norm_num⟩
  · exact ⟨448, 473, 689, by norm_num⟩
  · exact ⟨798, 554, 259, by norm_num⟩
  · exact ⟨2, 942, 668, by norm_num⟩
  · exact ⟨182, 689, 742, by norm_num⟩
  · exact ⟨577, 589, 448, by norm_num⟩
  · exact ⟨577, 589, 449, by norm_num⟩
  · exact ⟨872, 742, 2, by norm_num⟩
  · exact ⟨77, 742, 798, by norm_num⟩
  · exact ⟨333, 633, 652, by norm_num⟩
  · exact ⟨753, 214, 652, by norm_num⟩
  · exact ⟨312, 654, 654, by norm_num⟩
  · exact ⟨753, 214, 654, by norm_num⟩
  · exact ⟨147, 652, 823, by norm_num⟩
  · exact ⟨2, 847, 774, by norm_num⟩
  · exact ⟨577, 554, 493, by norm_num⟩
  · exact ⟨448, 424, 753, by norm_num⟩
  · exact ⟨238, 589, 799, by norm_num⟩
  · exact ⟨17, 1162, 448, by norm_num⟩
  · exact ⟨448, 603, 577, by norm_num⟩
  · exact ⟨77, 799, 753, by norm_num⟩
  · exact ⟨577, 399, 654, by norm_num⟩
  · exact ⟨312, 742, 577, by norm_num⟩
  · exact ⟨182, 652, 798, by norm_num⟩
  · exact ⟨182, 652, 799, by norm_num⟩
  · exact ⟨577, 424, 633, by norm_num⟩
  · exact ⟨448, 633, 554, by norm_num⟩
  · exact ⟨798, 249, 589, by norm_num⟩
  · exact ⟨52, 577, 1008, by norm_num⟩
  · exact ⟨448, 448, 742, by norm_num⟩
  · exact ⟨577, 589, 473, by norm_num⟩
  · exact ⟨448, 603, 589, by norm_num⟩
  · exact ⟨333, 654, 654, by norm_num⟩
  · exact ⟨77, 742, 823, by norm_num⟩
  · exact ⟨312, 742, 589, by norm_num⟩
  · exact ⟨577, 399, 668, by norm_num⟩
  · exact ⟨577, 514, 554, by norm_num⟩
  · exact ⟨753, 654, 239, by norm_num⟩
  · exact ⟨2, 847, 798, by norm_num⟩
  · exact ⟨217, 689, 742, by norm_num⟩
  · exact ⟨143, 753, 753, by norm_num⟩
  · exact ⟨448, 449, 753, by norm_num⟩
  · exact ⟨448, 689, 514, by norm_num⟩
  · exact ⟨577, 742, 333, by norm_num⟩
  · exact ⟨577, 424, 652, by norm_num⟩
  · exact ⟨448, 603, 603, by norm_num⟩
  · exact ⟨577, 424, 654, by norm_num⟩
  · exact ⟨753, 214, 689, by norm_num⟩
  · exact ⟨312, 742, 603, by norm_num⟩
  · exact ⟨448, 633, 577, by norm_num⟩
  · exact ⟨577, 589, 493, by norm_num⟩
  · exact ⟨753, 108, 799, by norm_num⟩
  · exact ⟨798, 799, 64, by norm_num⟩
  · exact ⟨17, 847, 798, by norm_num⟩
  · exact ⟨448, 473, 742, by norm_num⟩
  · exact ⟨753, 798, 113, by norm_num⟩
  · exact ⟨577, 399, 689, by norm_num⟩
  · exact ⟨753, 399, 514, by norm_num⟩
  · exact ⟨217, 847, 603, by norm_num⟩
  · exact ⟨577, 514, 577, by norm_num⟩
  · exact ⟨333, 668, 668, by norm_num⟩
  · exact ⟨448, 633, 589, by norm_num⟩
  · exact ⟨448, 449, 774, by norm_num⟩
  · exact ⟨2, 847, 823, by norm_num⟩
  · exact ⟨52, 847, 774, by norm_num⟩
  · exact ⟨448, 473, 753, by norm_num⟩
  · exact ⟨333, 753, 589, by norm_num⟩
  · exact ⟨333, 654, 689, by norm_num⟩
  · exact ⟨7, 872, 798, by norm_num⟩
  · exact ⟨7, 872, 799, by norm_num⟩
  · exact ⟨248, 1274, 157, by norm_num⟩
  · exact ⟨577, 514, 589, by norm_num⟩
  · exact ⟨798, 84, 799, by norm_num⟩
  · exact ⟨312, 1257, 113, by norm_num⟩
  · exact ⟨448, 493, 742, by norm_num⟩
  · exact ⟨448, 603, 633, by norm_num⟩
  · exact ⟨577, 554, 554, by norm_num⟩
  · exact ⟨2, 942, 742, by norm_num⟩
  · exact ⟨312, 742, 633, by norm_num⟩
  · exact ⟨753, 753, 182, by norm_num⟩
  · exact ⟨333, 753, 603, by norm_num⟩
  · exact ⟨312, 689, 689, by norm_num⟩
  · exact ⟨448, 689, 554, by norm_num⟩
  · exact ⟨147, 407, 1138, by norm_num⟩
  · exact ⟨448, 668, 577, by norm_num⟩
  · exact ⟨577, 514, 603, by norm_num⟩
  · exact ⟨753, 493, 449, by norm_num⟩
  · exact ⟨798, 449, 449, by norm_num⟩
  · exact ⟨52, 847, 798, by norm_num⟩
  · exact ⟨753, 203, 742, by norm_num⟩
  · exact ⟨798, 249, 652, by norm_num⟩
  · exact ⟨248, 654, 798, by norm_num⟩
  · exact ⟨798, 249, 654, by norm_num⟩
  · exact ⟨7, 872, 823, by norm_num⟩
  · exact ⟨448, 603, 652, by norm_num⟩
  · exact ⟨217, 689, 798, by norm_num⟩
  · exact ⟨448, 603, 654, by norm_num⟩
  · exact ⟨312, 742, 652, by norm_num⟩
  · exact ⟨2, 1257, 448, by norm_num⟩
  · exact ⟨577, 554, 577, by norm_num⟩
  · exact ⟨753, 203, 753, by norm_num⟩
  · exact ⟨798, 113, 799, by norm_num⟩
  · exact ⟨577, 742, 392, by norm_num⟩
  · exact ⟨872, 392, 448, by norm_num⟩
  · exact ⟨753, 798, 162, by norm_num⟩
  · exact ⟨448, 633, 633, by norm_num⟩
  · exact ⟨448, 753, 514, by norm_num⟩
  · exact ⟨753, 514, 449, by norm_num⟩
  · exact ⟨77, 267, 1373, by norm_num⟩
  · exact ⟨577, 399, 742, by norm_num⟩
  · exact ⟨448, 603, 668, by norm_num⟩
  · exact ⟨577, 554, 589, by norm_num⟩
  · exact ⟨2, 847, 872, by norm_num⟩
  · exact ⟨312, 742, 668, by norm_num⟩
  · exact ⟨753, 753, 217, by norm_num⟩
  · exact ⟨577, 514, 633, by norm_num⟩
  · exact ⟨238, 798, 689, by norm_num⟩
  · exact ⟨448, 689, 589, by norm_num⟩
  · exact ⟨872, 742, 113, by norm_num⟩
  · exact ⟨143, 1008, 577, by norm_num⟩
  · exact ⟨333, 654, 742, by norm_num⟩
  · exact ⟨182, 774, 774, by norm_num⟩
  · exact ⟨448, 449, 834, by norm_num⟩
  · exact ⟨217, 847, 668, by norm_num⟩
  · exact ⟨448, 633, 652, by norm_num⟩
  · exact ⟨577, 554, 603, by norm_num⟩
  · exact ⟨448, 633, 654, by norm_num⟩
  · exact ⟨798, 249, 689, by norm_num⟩
  · exact ⟨872, 392, 473, by norm_num⟩
  · exact ⟨333, 753, 652, by norm_num⟩
  · exact ⟨753, 493, 493, by norm_num⟩
  · exact ⟨448, 603, 689, by norm_num⟩
  · exact ⟨753, 399, 589, by norm_num⟩
  · exact ⟨2, 942, 798, by norm_num⟩
  · exact ⟨577, 589, 577, by norm_num⟩
  · exact ⟨753, 753, 238, by norm_num⟩
  · exact ⟨577, 514, 654, by norm_num⟩
  · exact ⟨52, 847, 847, by norm_num⟩
  · exact ⟨312, 942, 493, by norm_num⟩
  · exact ⟨312, 847, 589, by norm_num⟩
  · exact ⟨448, 633, 668, by norm_num⟩
  · exact ⟨577, 399, 774, by norm_num⟩
  · exact ⟨798, 399, 554, by norm_num⟩
  · exact ⟨2, 1257, 493, by norm_num⟩
  · exact ⟨217, 689, 847, by norm_num⟩
  · exact ⟨248, 753, 753, by norm_num⟩
  · exact ⟨577, 589, 589, by norm_num⟩

theorem chunk4 {n : ℕ}
    (h1 : 1755 < n) (h2 : n < 2006) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨17, 1162, 577, by norm_num⟩
  · exact ⟨872, 392, 493, by norm_num⟩
  · exact ⟨577, 774, 407, by norm_num⟩
  · exact ⟨577, 514, 668, by norm_num⟩
  · exact ⟨753, 493, 514, by norm_num⟩
  · exact ⟨333, 654, 774, by norm_num⟩
  · exact ⟨312, 847, 603, by norm_num⟩
  · exact ⟨248, 668, 847, by norm_num⟩
  · exact ⟨577, 554, 633, by norm_num⟩
  · exact ⟨753, 753, 259, by norm_num⟩
  · exact ⟨753, 214, 799, by norm_num⟩
  · exact ⟨577, 742, 448, by norm_num⟩
  · exact ⟨448, 668, 652, by norm_num⟩
  · exact ⟨577, 589, 603, by norm_num⟩
  · exact ⟨448, 668, 654, by norm_num⟩
  · exact ⟨52, 847, 872, by norm_num⟩
  · exact ⟨17, 1152, 603, by norm_num⟩
  · exact ⟨753, 753, 267, by norm_num⟩
  · exact ⟨577, 399, 798, by norm_num⟩
  · exact ⟨333, 753, 689, by norm_num⟩
  · exact ⟨798, 554, 424, by norm_num⟩
  · exact ⟨2, 977, 798, by norm_num⟩
  · exact ⟨448, 753, 577, by norm_num⟩
  · exact ⟨798, 799, 182, by norm_num⟩
  · exact ⟨577, 514, 689, by norm_num⟩
  · exact ⟨753, 514, 514, by norm_num⟩
  · exact ⟨577, 872, 333, by norm_num⟩
  · exact ⟨577, 554, 652, by norm_num⟩
  · exact ⟨448, 668, 668, by norm_num⟩
  · exact ⟨577, 554, 654, by norm_num⟩
  · exact ⟨798, 399, 589, by norm_num⟩
  · exact ⟨312, 872, 603, by norm_num⟩
  · exact ⟨143, 798, 847, by norm_num⟩
  · exact ⟨448, 689, 652, by norm_num⟩
  · exact ⟨448, 753, 589, by norm_num⟩
  · exact ⟨448, 689, 654, by norm_num⟩
  · exact ⟨577, 742, 473, by norm_num⟩
  · exact ⟨448, 603, 742, by norm_num⟩
  · exact ⟨942, 249, 603, by norm_num⟩
  · exact ⟨872, 654, 269, by norm_num⟩
  · exact ⟨312, 742, 742, by norm_num⟩
  · exact ⟨872, 742, 183, by norm_num⟩
  · exact ⟨3, 633, 1162, by norm_num⟩
  · exact ⟨577, 589, 633, by norm_num⟩
  · exact ⟨753, 493, 554, by norm_num⟩
  · exact ⟨798, 449, 554, by norm_num⟩
  · exact ⟨2, 977, 823, by norm_num⟩
  · exact ⟨182, 774, 847, by norm_num⟩
  · exact ⟨448, 603, 753, by norm_num⟩
  · exact ⟨448, 668, 689, by norm_num⟩
  · exact ⟨753, 399, 654, by norm_num⟩
  · exact ⟨312, 742, 753, by norm_num⟩
  · exact ⟨312, 942, 554, by norm_num⟩
  · exact ⟨872, 689, 248, by norm_num⟩
  · exact ⟨238, 798, 774, by norm_num⟩
  · exact ⟨798, 774, 239, by norm_num⟩
  · exact ⟨577, 742, 493, by norm_num⟩
  · exact ⟨143, 823, 847, by norm_num⟩
  · exact ⟨753, 654, 407, by norm_num⟩
  · exact ⟨217, 799, 799, by norm_num⟩
  · exact ⟨2, 942, 872, by norm_num⟩
  · exact ⟨217, 847, 753, by norm_num⟩
  · exact ⟨577, 589, 652, by norm_num⟩
  · exact ⟨143, 668, 1008, by norm_num⟩
  · exact ⟨577, 589, 654, by norm_num⟩
  · exact ⟨753, 514, 554, by norm_num⟩
  · exact ⟨872, 942, 8, by norm_num⟩
  · exact ⟨448, 633, 742, by norm_num⟩
  · exact ⟨577, 774, 473, by norm_num⟩
  · exact ⟨448, 603, 774, by norm_num⟩
  · exact ⟨448, 689, 689, by norm_num⟩
  · exact ⟨312, 847, 668, by norm_num⟩
  · exact ⟨333, 753, 742, by norm_num⟩
  · exact ⟨942, 774, 113, by norm_num⟩
  · exact ⟨798, 399, 633, by norm_num⟩
  · exact ⟨753, 654, 424, by norm_num⟩
  · exact ⟨872, 942, 18, by norm_num⟩
  · exact ⟨577, 514, 742, by norm_num⟩
  · exact ⟨577, 589, 668, by norm_num⟩
  · exact ⟨753, 493, 589, by norm_num⟩
  · exact ⟨798, 449, 589, by norm_num⟩
  · exact ⟨17, 1152, 668, by norm_num⟩
  · exact ⟨217, 847, 774, by norm_num⟩
  · exact ⟨333, 753, 753, by norm_num⟩
  · exact ⟨143, 1008, 689, by norm_num⟩
  · exact ⟨753, 399, 689, by norm_num⟩
  · exact ⟨872, 942, 28, by norm_num⟩
  · exact ⟨753, 823, 267, by norm_num⟩
  · exact ⟨577, 514, 753, by norm_num⟩
  · exact ⟨798, 249, 798, by norm_num⟩
  · exact ⟨248, 799, 799, by norm_num⟩
  · exact ⟨17, 1162, 668, by norm_num⟩
  · exact ⟨248, 753, 847, by norm_num⟩
  · exact ⟨753, 493, 603, by norm_num⟩
  · exact ⟨798, 449, 603, by norm_num⟩
  · exact ⟨798, 399, 654, by norm_num⟩
  · exact ⟨312, 742, 798, by norm_num⟩
  · exact ⟨448, 753, 652, by norm_num⟩
  · exact ⟨577, 269, 1008, by norm_num⟩
  · exact ⟨577, 589, 689, by norm_num⟩
  · exact ⟨753, 514, 589, by norm_num⟩
  · exact ⟨312, 942, 603, by norm_num⟩
  · exact ⟨448, 668, 742, by norm_num⟩
  · exact ⟨238, 798, 823, by norm_num⟩
  · exact ⟨312, 774, 774, by norm_num⟩
  · exact ⟨143, 269, 1449, by norm_num⟩
  · exact ⟨217, 847, 798, by norm_num⟩
  · exact ⟨753, 798, 312, by norm_num⟩
  · exact ⟨798, 799, 267, by norm_num⟩
  · exact ⟨577, 514, 774, by norm_num⟩
  · exact ⟨798, 514, 554, by norm_num⟩
  · exact ⟨872, 392, 603, by norm_num⟩
  · exact ⟨17, 689, 1162, by norm_num⟩
  · exact ⟨448, 668, 753, by norm_num⟩
  · exact ⟨753, 514, 603, by norm_num⟩
  · exact ⟨448, 449, 974, by norm_num⟩
  · exact ⟨17, 847, 1008, by norm_num⟩
  · exact ⟨577, 554, 742, by norm_num⟩
  · exact ⟨753, 753, 368, by norm_num⟩
  · exact ⟨38, 259, 1578, by norm_num⟩
  · exact ⟨248, 654, 974, by norm_num⟩
  · exact ⟨312, 742, 823, by norm_num⟩
  · exact ⟨872, 942, 64, by norm_num⟩
  · exact ⟨448, 689, 742, by norm_num⟩
  · exact ⟨753, 654, 473, by norm_num⟩
  · exact ⟨248, 799, 834, by norm_num⟩
  · exact ⟨2, 1247, 633, by norm_num⟩
  · exact ⟨238, 798, 847, by norm_num⟩
  · exact ⟨577, 554, 753, by norm_num⟩
  · exact ⟨312, 774, 799, by norm_num⟩
  · exact ⟨798, 399, 689, by norm_num⟩
  · exact ⟨217, 847, 823, by norm_num⟩
  · exact ⟨753, 823, 312, by norm_num⟩
  · exact ⟨577, 514, 798, by norm_num⟩
  · exact ⟨448, 689, 753, by norm_num⟩
  · exact ⟨872, 942, 77, by norm_num⟩
  · exact ⟨2, 1257, 633, by norm_num⟩
  · exact ⟨248, 668, 977, by norm_num⟩
  · exact ⟨753, 399, 742, by norm_num⟩
  · exact ⟨147, 774, 974, by norm_num⟩
  · exact ⟨577, 742, 577, by norm_num⟩
  · exact ⟨577, 872, 448, by norm_num⟩
  · exact ⟨753, 493, 652, by norm_num⟩
  · exact ⟨798, 449, 652, by norm_num⟩
  · exact ⟨753, 493, 654, by norm_num⟩
  · exact ⟨798, 449, 654, by norm_num⟩
  · exact ⟨942, 847, 113, by norm_num⟩
  · exact ⟨52, 689, 1162, by norm_num⟩
  · exact ⟨448, 633, 823, by norm_num⟩
  · exact ⟨753, 399, 753, by norm_num⟩
  · exact ⟨798, 554, 554, by norm_num⟩
  · exact ⟨52, 847, 1008, by norm_num⟩
  · exact ⟨577, 589, 742, by norm_num⟩
  · exact ⟨798, 799, 312, by norm_num⟩
  · exact ⟨248, 654, 1008, by norm_num⟩
  · exact ⟨448, 689, 774, by norm_num⟩
  · exact ⟨312, 847, 753, by norm_num⟩
  · exact ⟨753, 753, 407, by norm_num⟩
  · exact ⟨753, 493, 668, by norm_num⟩
  · exact ⟨798, 449, 668, by norm_num⟩
  · exact ⟨872, 392, 652, by norm_num⟩
  · exact ⟨2, 1247, 668, by norm_num⟩
  · exact ⟨872, 392, 654, by norm_num⟩
  · exact ⟨577, 589, 753, by norm_num⟩
  · exact ⟨312, 774, 834, by norm_num⟩
  · exact ⟨753, 514, 654, by norm_num⟩
  · exact ⟨577, 742, 603, by norm_num⟩
  · exact ⟨217, 834, 872, by norm_num⟩
  · exact ⟨248, 668, 1008, by norm_num⟩
  · exact ⟨577, 514, 834, by norm_num⟩
  · exact ⟨753, 399, 774, by norm_num⟩
  · exact ⟨872, 942, 113, by norm_num⟩
  · exact ⟨577, 774, 577, by norm_num⟩
  · exact ⟨333, 798, 798, by norm_num⟩
  · exact ⟨753, 753, 424, by norm_num⟩
  · exact ⟨3, 654, 1274, by norm_num⟩
  · exact ⟨872, 392, 668, by norm_num⟩
  · exact ⟨312, 774, 847, by norm_num⟩
  · exact ⟨238, 449, 1247, by norm_num⟩
  · exact ⟨753, 493, 689, by norm_num⟩
  · exact ⟨798, 449, 689, by norm_num⟩
  · exact ⟨312, 872, 753, by norm_num⟩
  · exact ⟨577, 514, 847, by norm_num⟩
  · exact ⟨798, 399, 742, by norm_num⟩
  · exact ⟨577, 589, 774, by norm_num⟩
  · exact ⟨798, 554, 589, by norm_num⟩
  · exact ⟨577, 872, 493, by norm_num⟩
  · exact ⟨448, 753, 742, by norm_num⟩
  · exact ⟨753, 823, 368, by norm_num⟩
  · exact ⟨798, 514, 633, by norm_num⟩
  · exact ⟨942, 157, 847, by norm_num⟩
  · exact ⟨872, 742, 333, by norm_num⟩
  · exact ⟨147, 554, 1247, by norm_num⟩
  · exact ⟨942, 514, 493, by norm_num⟩
  · exact ⟨753, 399, 798, by norm_num⟩
  · exact ⟨753, 399, 799, by norm_num⟩
  · exact ⟨577, 742, 633, by norm_num⟩
  · exact ⟨448, 633, 872, by norm_num⟩
  · exact ⟨448, 753, 753, by norm_num⟩
  · exact ⟨753, 753, 449, by norm_num⟩
  · exact ⟨753, 514, 689, by norm_num⟩
  · exact ⟨312, 847, 798, by norm_num⟩
  · exact ⟨753, 798, 407, by norm_num⟩
  · exact ⟨143, 654, 1162, by norm_num⟩
  · exact ⟨448, 689, 823, by norm_num⟩
  · exact ⟨753, 654, 554, by norm_num⟩
  · exact ⟨182, 407, 1373, by norm_num⟩
  · exact ⟨448, 668, 847, by norm_num⟩
  · exact ⟨577, 589, 798, by norm_num⟩
  · exact ⟨577, 589, 799, by norm_num⟩
  · exact ⟨798, 514, 654, by norm_num⟩
  · exact ⟨942, 392, 633, by norm_num⟩
  · exact ⟨753, 823, 392, by norm_num⟩
  · exact ⟨1138, 424, 407, by norm_num⟩
  · exact ⟨942, 514, 514, by norm_num⟩
  · exact ⟨577, 742, 652, by norm_num⟩
  · exact ⟨942, 847, 183, by norm_num⟩
  · exact ⟨577, 742, 654, by norm_num⟩
  · exact ⟨872, 654, 448, by norm_num⟩
  · exact ⟨448, 753, 774, by norm_num⟩
  · exact ⟨872, 942, 162, by norm_num⟩
  · exact ⟨17, 1162, 798, by norm_num⟩
  · exact ⟨333, 798, 847, by norm_num⟩
  · exact ⟨753, 753, 473, by norm_num⟩
  · exact ⟨798, 514, 668, by norm_num⟩
  · exact ⟨77, 742, 1162, by norm_num⟩
  · exact ⟨312, 847, 823, by norm_num⟩
  · exact ⟨753, 823, 407, by norm_num⟩
  · exact ⟨753, 654, 577, by norm_num⟩
  · exact ⟨798, 554, 633, by norm_num⟩
  · exact ⟨753, 399, 834, by norm_num⟩
  · exact ⟨577, 742, 668, by norm_num⟩
  · exact ⟨753, 493, 742, by norm_num⟩
  · exact ⟨798, 449, 742, by norm_num⟩
  · exact ⟨942, 249, 799, by norm_num⟩
  · exact ⟨2, 1247, 742, by norm_num⟩
  · exact ⟨942, 847, 203, by norm_num⟩
  · exact ⟨312, 847, 834, by norm_num⟩
  · exact ⟨77, 654, 1263, by norm_num⟩
  · exact ⟨798, 399, 798, by norm_num⟩
  · exact ⟨753, 654, 589, by norm_num⟩
  · exact ⟨872, 942, 183, by norm_num⟩
  · exact ⟨143, 1008, 847, by norm_num⟩
  · exact ⟨753, 493, 753, by norm_num⟩
  · exact ⟨753, 798, 449, by norm_num⟩
  · exact ⟨798, 514, 689, by norm_num⟩
  · exact ⟨942, 392, 668, by norm_num⟩
  · exact ⟨577, 774, 652, by norm_num⟩
  · exact ⟨798, 554, 652, by norm_num⟩
  · exact ⟨577, 774, 654, by norm_num⟩

theorem chunk5 {n : ℕ}
    (h1 : 2005 < n) (h2 : n < 2256) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨798, 554, 654, by norm_num⟩
  · exact ⟨312, 872, 823, by norm_num⟩
  · exact ⟨577, 742, 689, by norm_num⟩
  · exact ⟨753, 514, 742, by norm_num⟩
  · exact ⟨753, 654, 603, by norm_num⟩
  · exact ⟨448, 974, 589, by norm_num⟩
  · exact ⟨182, 1162, 668, by norm_num⟩
  · exact ⟨577, 589, 847, by norm_num⟩
  · exact ⟨942, 249, 823, by norm_num⟩
  · exact ⟨238, 514, 1263, by norm_num⟩
  · exact ⟨17, 847, 1152, by norm_num⟩
  · exact ⟨872, 392, 753, by norm_num⟩
  · exact ⟨312, 872, 834, by norm_num⟩
  · exact ⟨577, 774, 668, by norm_num⟩
  · exact ⟨753, 514, 753, by norm_num⟩
  · exact ⟨798, 449, 774, by norm_num⟩
  · exact ⟨2, 312, 1708, by norm_num⟩
  · exact ⟨448, 633, 942, by norm_num⟩
  · exact ⟨753, 798, 473, by norm_num⟩
  · exact ⟨753, 823, 449, by norm_num⟩
  · exact ⟨577, 872, 577, by norm_num⟩
  · exact ⟨942, 847, 238, by norm_num⟩
  · exact ⟨312, 774, 942, by norm_num⟩
  · exact ⟨1382, 399, 248, by norm_num⟩
  · exact ⟨942, 689, 399, by norm_num⟩
  · exact ⟨798, 399, 834, by norm_num⟩
  · exact ⟨942, 977, 113, by norm_num⟩
  · exact ⟨577, 514, 942, by norm_num⟩
  · exact ⟨872, 689, 473, by norm_num⟩
  · exact ⟨448, 753, 834, by norm_num⟩
  · exact ⟨248, 1274, 514, by norm_num⟩
  · exact ⟨942, 847, 248, by norm_num⟩
  · exact ⟨577, 589, 872, by norm_num⟩
  · exact ⟨77, 589, 1373, by norm_num⟩
  · exact ⟨753, 654, 633, by norm_num⟩
  · exact ⟨753, 514, 774, by norm_num⟩
  · exact ⟨872, 1152, 18, by norm_num⟩
  · exact ⟨577, 1449, 17, by norm_num⟩
  · exact ⟨448, 798, 798, by norm_num⟩
  · exact ⟨798, 449, 798, by norm_num⟩
  · exact ⟨448, 799, 799, by norm_num⟩
  · exact ⟨2, 1247, 798, by norm_num⟩
  · exact ⟨448, 753, 847, by norm_num⟩
  · exact ⟨753, 823, 473, by norm_num⟩
  · exact ⟨1382, 399, 269, by norm_num⟩
  · exact ⟨1138, 259, 654, by norm_num⟩
  · exact ⟨577, 872, 603, by norm_num⟩
  · exact ⟨312, 942, 799, by norm_num⟩
  · exact ⟨798, 514, 742, by norm_num⟩
  · exact ⟨942, 689, 424, by norm_num⟩
  · exact ⟨312, 872, 872, by norm_num⟩
  · exact ⟨2, 847, 1208, by norm_num⟩
  · exact ⟨448, 668, 942, by norm_num⟩
  · exact ⟨753, 654, 652, by norm_num⟩
  · exact ⟨753, 753, 554, by norm_num⟩
  · exact ⟨577, 742, 742, by norm_num⟩
  · exact ⟨872, 392, 798, by norm_num⟩
  · exact ⟨872, 392, 799, by norm_num⟩
  · exact ⟨248, 654, 1162, by norm_num⟩
  · exact ⟨753, 514, 798, by norm_num⟩
  · exact ⟨753, 514, 799, by norm_num⟩
  · exact ⟨52, 1382, 633, by norm_num⟩
  · exact ⟨577, 514, 977, by norm_num⟩
  · exact ⟨448, 798, 823, by norm_num⟩
  · exact ⟨798, 799, 473, by norm_num⟩
  · exact ⟨143, 654, 1274, by norm_num⟩
  · exact ⟨577, 742, 753, by norm_num⟩
  · exact ⟨448, 753, 872, by norm_num⟩
  · exact ⟨448, 974, 652, by norm_num⟩
  · exact ⟨753, 654, 668, by norm_num⟩
  · exact ⟨942, 392, 742, by norm_num⟩
  · exact ⟨312, 942, 823, by norm_num⟩
  · exact ⟨248, 668, 1162, by norm_num⟩
  · exact ⟨448, 689, 942, by norm_num⟩
  · exact ⟨448, 798, 834, by norm_num⟩
  · exact ⟨448, 799, 834, by norm_num⟩
  · exact ⟨577, 872, 633, by norm_num⟩
  · exact ⟨753, 753, 577, by norm_num⟩
  · exact ⟨942, 774, 368, by norm_num⟩
  · exact ⟨143, 668, 1274, by norm_num⟩
  · exact ⟨798, 514, 774, by norm_num⟩
  · exact ⟨872, 392, 823, by norm_num⟩
  · exact ⟨312, 942, 834, by norm_num⟩
  · exact ⟨942, 514, 633, by norm_num⟩
  · exact ⟨798, 799, 493, by norm_num⟩
  · exact ⟨1138, 399, 554, by norm_num⟩
  · exact ⟨77, 1767, 248, by norm_num⟩
  · exact ⟨577, 742, 774, by norm_num⟩
  · exact ⟨798, 554, 742, by norm_num⟩
  · exact ⟨753, 753, 589, by norm_num⟩
  · exact ⟨753, 654, 689, by norm_num⟩
  · exact ⟨942, 1152, 3, by norm_num⟩
  · exact ⟨872, 392, 834, by norm_num⟩
  · exact ⟨577, 514, 1008, by norm_num⟩
  · exact ⟨448, 1138, 514, by norm_num⟩
  · exact ⟨753, 514, 834, by norm_num⟩
  · exact ⟨942, 977, 183, by norm_num⟩
  · exact ⟨577, 872, 654, by norm_num⟩
  · exact ⟨577, 774, 753, by norm_num⟩
  · exact ⟨753, 798, 554, by norm_num⟩
  · exact ⟨2, 942, 1162, by norm_num⟩
  · exact ⟨872, 742, 493, by norm_num⟩
  · exact ⟨577, 589, 942, by norm_num⟩
  · exact ⟨753, 753, 603, by norm_num⟩
  · exact ⟨798, 514, 798, by norm_num⟩
  · exact ⟨798, 514, 799, by norm_num⟩
  · exact ⟨942, 1152, 18, by norm_num⟩
  · exact ⟨798, 1313, 2, by norm_num⟩
  · exact ⟨753, 514, 847, by norm_num⟩
  · exact ⟨872, 654, 589, by norm_num⟩
  · exact ⟨1138, 4, 974, by norm_num⟩
  · exact ⟨577, 742, 798, by norm_num⟩
  · exact ⟨577, 742, 799, by norm_num⟩
  · exact ⟨448, 799, 872, by norm_num⟩
  · exact ⟨798, 59, 1263, by norm_num⟩
  · exact ⟨17, 1162, 942, by norm_num⟩
  · exact ⟨942, 847, 333, by norm_num⟩
  · exact ⟨942, 774, 407, by norm_num⟩
  · exact ⟨942, 514, 668, by norm_num⟩
  · exact ⟨577, 774, 774, by norm_num⟩
  · exact ⟨798, 554, 774, by norm_num⟩
  · exact ⟨17, 847, 1263, by norm_num⟩
  · exact ⟨753, 798, 577, by norm_num⟩
  · exact ⟨872, 654, 603, by norm_num⟩
  · exact ⟨753, 823, 554, by norm_num⟩
  · exact ⟨2, 977, 1152, by norm_num⟩
  · exact ⟨942, 392, 798, by norm_num⟩
  · exact ⟨942, 249, 942, by norm_num⟩
  · exact ⟨182, 689, 1263, by norm_num⟩
  · exact ⟨798, 514, 823, by norm_num⟩
  · exact ⟨872, 392, 872, by norm_num⟩
  · exact ⟨872, 1152, 113, by norm_num⟩
  · exact ⟨577, 872, 689, by norm_num⟩
  · exact ⟨753, 753, 633, by norm_num⟩
  · exact ⟨753, 798, 589, by norm_num⟩
  · exact ⟨2, 977, 1162, by norm_num⟩
  · exact ⟨577, 742, 823, by norm_num⟩
  · exact ⟨448, 753, 942, by norm_num⟩
  · exact ⟨448, 449, 1247, by norm_num⟩
  · exact ⟨942, 514, 689, by norm_num⟩
  · exact ⟨798, 514, 834, by norm_num⟩
  · exact ⟨872, 942, 333, by norm_num⟩
  · exact ⟨2, 182, 1964, by norm_num⟩
  · exact ⟨753, 654, 742, by norm_num⟩
  · exact ⟨798, 554, 798, by norm_num⟩
  · exact ⟨798, 554, 799, by norm_num⟩
  · exact ⟨2, 942, 1208, by norm_num⟩
  · exact ⟨753, 823, 577, by norm_num⟩
  · exact ⟨753, 798, 603, by norm_num⟩
  · exact ⟨238, 1263, 654, by norm_num⟩
  · exact ⟨17, 1162, 977, by norm_num⟩
  · exact ⟨942, 392, 823, by norm_num⟩
  · exact ⟨753, 753, 652, by norm_num⟩
  · exact ⟨798, 514, 847, by norm_num⟩
  · exact ⟨753, 654, 753, by norm_num⟩
  · exact ⟨798, 774, 589, by norm_num⟩
  · exact ⟨52, 847, 1263, by norm_num⟩
  · exact ⟨448, 1138, 577, by norm_num⟩
  · exact ⟨872, 689, 603, by norm_num⟩
  · exact ⟨753, 823, 589, by norm_num⟩
  · exact ⟨577, 742, 847, by norm_num⟩
  · exact ⟨942, 977, 248, by norm_num⟩
  · exact ⟨872, 742, 554, by norm_num⟩
  · exact ⟨217, 689, 1263, by norm_num⟩
  · exact ⟨1138, 399, 633, by norm_num⟩
  · exact ⟨798, 399, 974, by norm_num⟩
  · exact ⟨312, 1257, 603, by norm_num⟩
  · exact ⟨248, 668, 1257, by norm_num⟩
  · exact ⟨753, 753, 668, by norm_num⟩
  · exact ⟨798, 774, 603, by norm_num⟩
  · exact ⟨248, 654, 1274, by norm_num⟩
  · exact ⟨17, 1152, 1008, by norm_num⟩
  · exact ⟨872, 654, 652, by norm_num⟩
  · exact ⟨753, 823, 603, by norm_num⟩
  · exact ⟨872, 654, 654, by norm_num⟩
  · exact ⟨753, 654, 774, by norm_num⟩
  · exact ⟨872, 942, 368, by norm_num⟩
  · exact ⟨577, 157, 1449, by norm_num⟩
  · exact ⟨753, 798, 633, by norm_num⟩
  · exact ⟨577, 774, 834, by norm_num⟩
  · exact ⟨798, 799, 589, by norm_num⟩
  · exact ⟨17, 1162, 1008, by norm_num⟩
  · exact ⟨448, 798, 942, by norm_num⟩
  · exact ⟨448, 799, 942, by norm_num⟩
  · exact ⟨238, 1263, 689, by norm_num⟩
  · exact ⟨577, 742, 872, by norm_num⟩
  · exact ⟨312, 872, 1008, by norm_num⟩
  · exact ⟨872, 1152, 169, by norm_num⟩
  · exact ⟨872, 654, 668, by norm_num⟩
  · exact ⟨753, 753, 689, by norm_num⟩
  · exact ⟨312, 942, 942, by norm_num⟩
  · exact ⟨182, 1767, 248, by norm_num⟩
  · exact ⟨577, 774, 847, by norm_num⟩
  · exact ⟨798, 554, 847, by norm_num⟩
  · exact ⟨798, 799, 603, by norm_num⟩
  · exact ⟨2, 942, 1257, by norm_num⟩
  · exact ⟨577, 872, 753, by norm_num⟩
  · exact ⟨753, 798, 652, by norm_num⟩
  · exact ⟨143, 798, 1263, by norm_num⟩
  · exact ⟨753, 654, 798, by norm_num⟩
  · exact ⟨753, 654, 799, by norm_num⟩
  · exact ⟨872, 1152, 183, by norm_num⟩
  · exact ⟨942, 689, 577, by norm_num⟩
  · exact ⟨753, 823, 633, by norm_num⟩
  · exact ⟨448, 1208, 554, by norm_num⟩
  · exact ⟨248, 1274, 689, by norm_num⟩
  · exact ⟨52, 1152, 1008, by norm_num⟩
  · exact ⟨872, 689, 652, by norm_num⟩
  · exact ⟨1138, 424, 652, by norm_num⟩
  · exact ⟨872, 654, 689, by norm_num⟩
  · exact ⟨1138, 424, 654, by norm_num⟩
  · exact ⟨872, 742, 603, by norm_num⟩
  · exact ⟨2, 942, 1274, by norm_num⟩
  · exact ⟨753, 798, 668, by norm_num⟩
  · exact ⟨942, 689, 589, by norm_num⟩
  · exact ⟨872, 942, 407, by norm_num⟩
  · exact ⟨2, 847, 1373, by norm_num⟩
  · exact ⟨577, 774, 872, by norm_num⟩
  · exact ⟨798, 774, 652, by norm_num⟩
  · exact ⟨448, 1263, 514, by norm_num⟩
  · exact ⟨798, 774, 654, by norm_num⟩
  · exact ⟨872, 1152, 203, by norm_num⟩
  · exact ⟨753, 823, 652, by norm_num⟩
  · exact ⟨872, 689, 668, by norm_num⟩
  · exact ⟨798, 799, 633, by norm_num⟩
  · exact ⟨312, 942, 977, by norm_num⟩
  · exact ⟨52, 1382, 798, by norm_num⟩
  · exact ⟨248, 1008, 977, by norm_num⟩
  · exact ⟨942, 689, 603, by norm_num⟩
  · exact ⟨753, 1313, 169, by norm_num⟩
  · exact ⟨2, 977, 1257, by norm_num⟩
  · exact ⟨942, 847, 448, by norm_num⟩
  · exact ⟨872, 942, 424, by norm_num⟩
  · exact ⟨2, 974, 1263, by norm_num⟩
  · exact ⟨753, 798, 689, by norm_num⟩
  · exact ⟨753, 654, 834, by norm_num⟩
  · exact ⟨2, 977, 1263, by norm_num⟩
  · exact ⟨577, 514, 1152, by norm_num⟩
  · exact ⟨753, 823, 668, by norm_num⟩
  · exact ⟨448, 974, 823, by norm_num⟩
  · exact ⟨17, 847, 1382, by norm_num⟩
  · exact ⟨577, 872, 798, by norm_num⟩
  · exact ⟨753, 753, 742, by norm_num⟩
  · exact ⟨798, 799, 652, by norm_num⟩
  · exact ⟨872, 689, 689, by norm_num⟩
  · exact ⟨798, 799, 654, by norm_num⟩
  · exact ⟨942, 977, 333, by norm_num⟩
  · exact ⟨577, 514, 1162, by norm_num⟩
  · exact ⟨753, 654, 847, by norm_num⟩
  · exact ⟨942, 514, 799, by norm_num⟩

theorem chunk6 {n : ℕ}
    (h1 : 2255 < n) (h2 : n < 2506) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨448, 974, 834, by norm_num⟩
  · exact ⟨2, 1247, 1008, by norm_num⟩
  · exact ⟨143, 1138, 977, by norm_num⟩
  · exact ⟨753, 753, 753, by norm_num⟩
  · exact ⟨143, 668, 1449, by norm_num⟩
  · exact ⟨798, 774, 689, by norm_num⟩
  · exact ⟨872, 942, 448, by norm_num⟩
  · exact ⟨872, 942, 449, by norm_num⟩
  · exact ⟨942, 689, 633, by norm_num⟩
  · exact ⟨798, 799, 668, by norm_num⟩
  · exact ⟨872, 742, 652, by norm_num⟩
  · exact ⟨2, 1257, 1008, by norm_num⟩
  · exact ⟨872, 654, 742, by norm_num⟩
  · exact ⟨448, 974, 847, by norm_num⟩
  · exact ⟨942, 774, 554, by norm_num⟩
  · exact ⟨1313, 269, 689, by norm_num⟩
  · exact ⟨577, 872, 823, by norm_num⟩
  · exact ⟨872, 1152, 249, by norm_num⟩
  · exact ⟨1382, 259, 633, by norm_num⟩
  · exact ⟨753, 514, 1008, by norm_num⟩
  · exact ⟨942, 392, 942, by norm_num⟩
  · exact ⟨942, 1152, 183, by norm_num⟩
  · exact ⟨448, 668, 1162, by norm_num⟩
  · exact ⟨753, 654, 872, by norm_num⟩
  · exact ⟨753, 753, 774, by norm_num⟩
  · exact ⟨52, 847, 1382, by norm_num⟩
  · exact ⟨872, 742, 668, by norm_num⟩
  · exact ⟨577, 872, 834, by norm_num⟩
  · exact ⟨1313, 368, 603, by norm_num⟩
  · exact ⟨942, 689, 654, by norm_num⟩
  · exact ⟨798, 799, 689, by norm_num⟩
  · exact ⟨872, 942, 473, by norm_num⟩
  · exact ⟨448, 1263, 577, by norm_num⟩
  · exact ⟨798, 514, 977, by norm_num⟩
  · exact ⟨942, 514, 834, by norm_num⟩
  · exact ⟨872, 1152, 267, by norm_num⟩
  · exact ⟨2, 977, 1313, by norm_num⟩
  · exact ⟨753, 798, 742, by norm_num⟩
  · exact ⟨798, 554, 942, by norm_num⟩
  · exact ⟨1382, 259, 654, by norm_num⟩
  · exact ⟨577, 872, 847, by norm_num⟩
  · exact ⟨182, 977, 1138, by norm_num⟩
  · exact ⟨753, 1138, 407, by norm_num⟩
  · exact ⟨942, 689, 668, by norm_num⟩
  · exact ⟨872, 654, 774, by norm_num⟩
  · exact ⟨77, 977, 1247, by norm_num⟩
  · exact ⟨147, 577, 1578, by norm_num⟩
  · exact ⟨872, 689, 742, by norm_num⟩
  · exact ⟨753, 753, 798, by norm_num⟩
  · exact ⟨753, 753, 799, by norm_num⟩
  · exact ⟨52, 1382, 872, by norm_num⟩
  · exact ⟨872, 942, 493, by norm_num⟩
  · exact ⟨942, 392, 974, by norm_num⟩
  · exact ⟨1382, 259, 668, by norm_num⟩
  · exact ⟨448, 1208, 654, by norm_num⟩
  · exact ⟨942, 392, 977, by norm_num⟩
  · exact ⟨577, 157, 1578, by norm_num⟩
  · exact ⟨143, 1008, 1162, by norm_num⟩
  · exact ⟨798, 774, 742, by norm_num⟩
  · exact ⟨753, 1138, 424, by norm_num⟩
  · exact ⟨3, 689, 1624, by norm_num⟩
  · exact ⟨17, 1162, 1138, by norm_num⟩
  · exact ⟨753, 823, 742, by norm_num⟩
  · exact ⟨942, 774, 603, by norm_num⟩
  · exact ⟨942, 689, 689, by norm_num⟩
  · exact ⟨577, 872, 872, by norm_num⟩
  · exact ⟨312, 872, 1138, by norm_num⟩
  · exact ⟨1313, 1008, 2, by norm_num⟩
  · exact ⟨872, 654, 798, by norm_num⟩
  · exact ⟨753, 798, 774, by norm_num⟩
  · exact ⟨798, 554, 974, by norm_num⟩
  · exact ⟨577, 742, 1008, by norm_num⟩
  · exact ⟨872, 942, 514, by norm_num⟩
  · exact ⟨753, 753, 823, by norm_num⟩
  · exact ⟨1382, 259, 689, by norm_num⟩
  · exact ⟨7, 1162, 1162, by norm_num⟩
  · exact ⟨942, 1152, 238, by norm_num⟩
  · exact ⟨942, 1152, 239, by norm_num⟩
  · exact ⟨2, 1534, 798, by norm_num⟩
  · exact ⟨872, 689, 774, by norm_num⟩
  · exact ⟨1138, 399, 799, by norm_num⟩
  · exact ⟨1382, 157, 798, by norm_num⟩
  · exact ⟨577, 514, 1247, by norm_num⟩
  · exact ⟨798, 799, 742, by norm_num⟩
  · exact ⟨753, 753, 834, by norm_num⟩
  · exact ⟨17, 1162, 1162, by norm_num⟩
  · exact ⟨942, 392, 1008, by norm_num⟩
  · exact ⟨942, 847, 554, by norm_num⟩
  · exact ⟨448, 633, 1263, by norm_num⟩
  · exact ⟨448, 689, 1208, by norm_num⟩
  · exact ⟨798, 774, 774, by norm_num⟩
  · exact ⟨2, 2107, 238, by norm_num⟩
  · exact ⟨1138, 633, 577, by norm_num⟩
  · exact ⟨753, 798, 798, by norm_num⟩
  · exact ⟨753, 798, 799, by norm_num⟩
  · exact ⟨248, 654, 1449, by norm_num⟩
  · exact ⟨182, 1162, 1008, by norm_num⟩
  · exact ⟨753, 753, 847, by norm_num⟩
  · exact ⟨1138, 1208, 8, by norm_num⟩
  · exact ⟨448, 633, 1274, by norm_num⟩
  · exact ⟨872, 742, 742, by norm_num⟩
  · exact ⟨872, 1152, 333, by norm_num⟩
  · exact ⟨2, 974, 1382, by norm_num⟩
  · exact ⟨872, 689, 798, by norm_num⟩
  · exact ⟨872, 654, 834, by norm_num⟩
  · exact ⟨1138, 424, 799, by norm_num⟩
  · exact ⟨942, 157, 1263, by norm_num⟩
  · exact ⟨942, 1152, 269, by norm_num⟩
  · exact ⟨448, 974, 942, by norm_num⟩
  · exact ⟨448, 1263, 654, by norm_num⟩
  · exact ⟨942, 847, 577, by norm_num⟩
  · exact ⟨872, 742, 753, by norm_num⟩
  · exact ⟨872, 942, 554, by norm_num⟩
  · exact ⟨248, 1274, 847, by norm_num⟩
  · exact ⟨798, 774, 798, by norm_num⟩
  · exact ⟨798, 774, 799, by norm_num⟩
  · exact ⟨52, 577, 1743, by norm_num⟩
  · exact ⟨872, 654, 847, by norm_num⟩
  · exact ⟨753, 798, 823, by norm_num⟩
  · exact ⟨753, 823, 799, by norm_num⟩
  · exact ⟨448, 1274, 654, by norm_num⟩
  · exact ⟨217, 1152, 1008, by norm_num⟩
  · exact ⟨753, 753, 872, by norm_num⟩
  · exact ⟨448, 668, 1263, by norm_num⟩
  · exact ⟨798, 1313, 269, by norm_num⟩
  · exact ⟨753, 654, 974, by norm_num⟩
  · exact ⟨52, 2082, 248, by norm_num⟩
  · exact ⟨248, 753, 1382, by norm_num⟩
  · exact ⟨872, 689, 823, by norm_num⟩
  · exact ⟨753, 798, 834, by norm_num⟩
  · exact ⟨1382, 157, 847, by norm_num⟩
  · exact ⟨17, 1162, 1208, by norm_num⟩
  · exact ⟨872, 742, 774, by norm_num⟩
  · exact ⟨1138, 4, 1247, by norm_num⟩
  · exact ⟨448, 668, 1274, by norm_num⟩
  · exact ⟨577, 872, 942, by norm_num⟩
  · exact ⟨942, 847, 603, by norm_num⟩
  · exact ⟨2, 942, 1449, by norm_num⟩
  · exact ⟨248, 1008, 1138, by norm_num⟩
  · exact ⟨798, 799, 798, by norm_num⟩
  · exact ⟨798, 799, 799, by norm_num⟩
  · exact ⟨2, 1257, 1138, by norm_num⟩
  · exact ⟨753, 798, 847, by norm_num⟩
  · exact ⟨753, 823, 823, by norm_num⟩
  · exact ⟨448, 689, 1263, by norm_num⟩
  · exact ⟨2, 1247, 1152, by norm_num⟩
  · exact ⟨872, 392, 1138, by norm_num⟩
  · exact ⟨872, 942, 589, by norm_num⟩
  · exact ⟨1138, 633, 633, by norm_num⟩
  · exact ⟨942, 689, 774, by norm_num⟩
  · exact ⟨798, 774, 834, by norm_num⟩
  · exact ⟨147, 1767, 493, by norm_num⟩
  · exact ⟨872, 689, 847, by norm_num⟩
  · exact ⟨448, 1138, 823, by norm_num⟩
  · exact ⟨753, 823, 834, by norm_num⟩
  · exact ⟨2, 1247, 1162, by norm_num⟩
  · exact ⟨872, 742, 798, by norm_num⟩
  · exact ⟨872, 742, 799, by norm_num⟩
  · exact ⟨143, 1008, 1263, by norm_num⟩
  · exact ⟨753, 654, 1008, by norm_num⟩
  · exact ⟨872, 392, 1152, by norm_num⟩
  · exact ⟨872, 942, 603, by norm_num⟩
  · exact ⟨248, 1008, 1162, by norm_num⟩
  · exact ⟨798, 774, 847, by norm_num⟩
  · exact ⟨798, 799, 823, by norm_num⟩
  · exact ⟨2, 1257, 1162, by norm_num⟩
  · exact ⟨942, 847, 633, by norm_num⟩
  · exact ⟨753, 823, 847, by norm_num⟩
  · exact ⟨77, 974, 1373, by norm_num⟩
  · exact ⟨1138, 633, 654, by norm_num⟩
  · exact ⟨577, 872, 977, by norm_num⟩
  · exact ⟨942, 1152, 333, by norm_num⟩
  · exact ⟨2, 977, 1449, by norm_num⟩
  · exact ⟨942, 689, 798, by norm_num⟩
  · exact ⟨942, 689, 799, by norm_num⟩
  · exact ⟨798, 799, 834, by norm_num⟩
  · exact ⟨7, 1162, 1263, by norm_num⟩
  · exact ⟨872, 689, 872, by norm_num⟩
  · exact ⟨1138, 424, 872, by norm_num⟩
  · exact ⟨1382, 399, 654, by norm_num⟩
  · exact ⟨17, 1162, 1257, by norm_num⟩
  · exact ⟨872, 742, 823, by norm_num⟩
  · exact ⟨217, 974, 1247, by norm_num⟩
  · exact ⟨1138, 633, 668, by norm_num⟩
  · exact ⟨753, 1263, 424, by norm_num⟩
  · exact ⟨942, 847, 652, by norm_num⟩
  · exact ⟨17, 1162, 1263, by norm_num⟩
  · exact ⟨942, 847, 654, by norm_num⟩
  · exact ⟨798, 799, 847, by norm_num⟩
  · exact ⟨333, 1138, 974, by norm_num⟩
  · exact ⟨217, 847, 1382, by norm_num⟩
  · exact ⟨872, 942, 633, by norm_num⟩
  · exact ⟨753, 823, 872, by norm_num⟩
  · exact ⟨1382, 399, 668, by norm_num⟩
  · exact ⟨798, 514, 1138, by norm_num⟩
  · exact ⟨312, 1162, 977, by norm_num⟩
  · exact ⟨17, 1767, 668, by norm_num⟩
  · exact ⟨448, 1263, 742, by norm_num⟩
  · exact ⟨942, 689, 823, by norm_num⟩
  · exact ⟨448, 799, 1208, by norm_num⟩
  · exact ⟨143, 1624, 689, by norm_num⟩
  · exact ⟨942, 847, 668, by norm_num⟩
  · exact ⟨942, 774, 742, by norm_num⟩
  · exact ⟨1138, 1208, 113, by norm_num⟩
  · exact ⟨1138, 633, 689, by norm_num⟩
  · exact ⟨872, 742, 847, by norm_num⟩
  · exact ⟨942, 1152, 368, by norm_num⟩
  · exact ⟨448, 633, 1382, by norm_num⟩
  · exact ⟨448, 1008, 1008, by norm_num⟩
  · exact ⟨942, 689, 834, by norm_num⟩
  · exact ⟨872, 942, 652, by norm_num⟩
  · exact ⟨2, 1257, 1208, by norm_num⟩
  · exact ⟨872, 654, 942, by norm_num⟩
  · exact ⟨798, 799, 872, by norm_num⟩
  · exact ⟨1382, 399, 689, by norm_num⟩
  · exact ⟨577, 742, 1152, by norm_num⟩
  · exact ⟨942, 392, 1138, by norm_num⟩
  · exact ⟨942, 977, 554, by norm_num⟩
  · exact ⟨798, 514, 1162, by norm_num⟩
  · exact ⟨753, 514, 1208, by norm_num⟩
  · exact ⟨77, 1247, 1152, by norm_num⟩
  · exact ⟨52, 847, 1578, by norm_num⟩
  · exact ⟨942, 689, 847, by norm_num⟩
  · exact ⟨333, 1138, 1008, by norm_num⟩
  · exact ⟨753, 753, 974, by norm_num⟩
  · exact ⟨577, 742, 1162, by norm_num⟩
  · exact ⟨872, 942, 668, by norm_num⟩
  · exact ⟨753, 753, 977, by norm_num⟩
  · exact ⟨217, 689, 1578, by norm_num⟩
  · exact ⟨448, 1263, 774, by norm_num⟩
  · exact ⟨872, 742, 872, by norm_num⟩
  · exact ⟨2, 312, 2173, by norm_num⟩
  · exact ⟨1382, 259, 847, by norm_num⟩
  · exact ⟨577, 774, 1138, by norm_num⟩
  · exact ⟨942, 774, 774, by norm_num⟩
  · exact ⟨143, 654, 1694, by norm_num⟩
  · exact ⟨577, 1247, 668, by norm_num⟩
  · exact ⟨753, 798, 942, by norm_num⟩
  · exact ⟨753, 1138, 603, by norm_num⟩
  · exact ⟨577, 514, 1404, by norm_num⟩
  · exact ⟨942, 977, 577, by norm_num⟩
  · exact ⟨872, 1152, 473, by norm_num⟩
  · exact ⟨448, 668, 1382, by norm_num⟩
  · exact ⟨798, 1208, 493, by norm_num⟩
  · exact ⟨872, 654, 974, by norm_num⟩
  · exact ⟨942, 1152, 407, by norm_num⟩
  · exact ⟨1382, 977, 143, by norm_num⟩
  · exact ⟨872, 689, 942, by norm_num⟩
  · exact ⟨1138, 424, 942, by norm_num⟩
  · exact ⟨143, 668, 1694, by norm_num⟩

theorem chunk7 {n : ℕ}
    (h1 : 2505 < n) (h2 : n < 2756) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨182, 1162, 1162, by norm_num⟩
  · exact ⟨217, 1152, 1138, by norm_num⟩
  · exact ⟨942, 977, 589, by norm_num⟩
  · exact ⟨38, 1208, 1263, by norm_num⟩
  · exact ⟨448, 799, 1263, by norm_num⟩
  · exact ⟨1138, 399, 974, by norm_num⟩
  · exact ⟨2, 1247, 1263, by norm_num⟩
  · exact ⟨798, 1138, 577, by norm_num⟩
  · exact ⟨798, 774, 942, by norm_num⟩
  · exact ⟨942, 774, 799, by norm_num⟩
  · exact ⟨2, 1257, 1257, by norm_num⟩
  · exact ⟨872, 1152, 493, by norm_num⟩
  · exact ⟨753, 823, 942, by norm_num⟩
  · exact ⟨248, 1008, 1263, by norm_num⟩
  · exact ⟨798, 514, 1208, by norm_num⟩
  · exact ⟨217, 1152, 1152, by norm_num⟩
  · exact ⟨942, 977, 603, by norm_num⟩
  · exact ⟨2, 1247, 1274, by norm_num⟩
  · exact ⟨753, 1138, 633, by norm_num⟩
  · exact ⟨577, 974, 974, by norm_num⟩
  · exact ⟨248, 654, 1624, by norm_num⟩
  · exact ⟨577, 742, 1208, by norm_num⟩
  · exact ⟨577, 974, 977, by norm_num⟩
  · exact ⟨1138, 1208, 183, by norm_num⟩
  · exact ⟨753, 514, 1263, by norm_num⟩
  · exact ⟨942, 847, 742, by norm_num⟩
  · exact ⟨77, 1247, 1208, by norm_num⟩
  · exact ⟨2, 1257, 1274, by norm_num⟩
  · exact ⟨872, 654, 1008, by norm_num⟩
  · exact ⟨872, 689, 974, by norm_num⟩
  · exact ⟨1138, 424, 974, by norm_num⟩
  · exact ⟨17, 1257, 1263, by norm_num⟩
  · exact ⟨872, 689, 977, by norm_num⟩
  · exact ⟨798, 799, 942, by norm_num⟩
  · exact ⟨577, 514, 1449, by norm_num⟩
  · exact ⟨753, 514, 1274, by norm_num⟩
  · exact ⟨942, 847, 753, by norm_num⟩
  · exact ⟨753, 1138, 652, by norm_num⟩
  · exact ⟨18, 1263, 1263, by norm_num⟩
  · exact ⟨753, 654, 1138, by norm_num⟩
  · exact ⟨798, 774, 974, by norm_num⟩
  · exact ⟨1382, 157, 1008, by norm_num⟩
  · exact ⟨1138, 1263, 147, by norm_num⟩
  · exact ⟨798, 774, 977, by norm_num⟩
  · exact ⟨942, 774, 834, by norm_num⟩
  · exact ⟨7, 1162, 1382, by norm_num⟩
  · exact ⟨942, 977, 633, by norm_num⟩
  · exact ⟨753, 823, 977, by norm_num⟩
  · exact ⟨2, 974, 1578, by norm_num⟩
  · exact ⟨7, 1274, 1274, by norm_num⟩
  · exact ⟨872, 742, 942, by norm_num⟩
  · exact ⟨312, 872, 1373, by norm_num⟩
  · exact ⟨448, 1263, 847, by norm_num⟩
  · exact ⟨577, 974, 1008, by norm_num⟩
  · exact ⟨448, 974, 1138, by norm_num⟩
  · exact ⟨17, 1162, 1382, by norm_num⟩
  · exact ⟨2, 1247, 1313, by norm_num⟩
  · exact ⟨942, 774, 847, by norm_num⟩
  · exact ⟨1313, 4, 1247, by norm_num⟩
  · exact ⟨798, 1274, 493, by norm_num⟩
  · exact ⟨577, 742, 1247, by norm_num⟩
  · exact ⟨872, 942, 753, by norm_num⟩
  · exact ⟨143, 1578, 847, by norm_num⟩
  · exact ⟨872, 689, 1008, by norm_num⟩
  · exact ⟨1138, 424, 1008, by norm_num⟩
  · exact ⟨798, 799, 974, by norm_num⟩
  · exact ⟨2, 1257, 1313, by norm_num⟩
  · exact ⟨942, 689, 942, by norm_num⟩
  · exact ⟨798, 799, 977, by norm_num⟩
  · exact ⟨798, 514, 1263, by norm_num⟩
  · exact ⟨577, 742, 1257, by norm_num⟩
  · exact ⟨217, 1152, 1208, by norm_num⟩
  · exact ⟨872, 1152, 554, by norm_num⟩
  · exact ⟨3, 1313, 1263, by norm_num⟩
  · exact ⟨798, 774, 1008, by norm_num⟩
  · exact ⟨182, 1152, 1247, by norm_num⟩
  · exact ⟨577, 742, 1263, by norm_num⟩
  · exact ⟨798, 1208, 577, by norm_num⟩
  · exact ⟨753, 823, 1008, by norm_num⟩
  · exact ⟨1138, 1208, 239, by norm_num⟩
  · exact ⟨38, 1274, 1274, by norm_num⟩
  · exact ⟨942, 847, 798, by norm_num⟩
  · exact ⟨872, 942, 774, by norm_num⟩
  · exact ⟨1313, 1274, 2, by norm_num⟩
  · exact ⟨798, 1138, 654, by norm_num⟩
  · exact ⟨872, 742, 977, by norm_num⟩
  · exact ⟨2, 847, 1743, by norm_num⟩
  · exact ⟨753, 1263, 577, by norm_num⟩
  · exact ⟨448, 1008, 1138, by norm_num⟩
  · exact ⟨798, 1208, 589, by norm_num⟩
  · exact ⟨52, 1382, 1162, by norm_num⟩
  · exact ⟨77, 1257, 1263, by norm_num⟩
  · exact ⟨238, 1208, 1152, by norm_num⟩
  · exact ⟨798, 554, 1247, by norm_num⟩
  · exact ⟨1313, 633, 654, by norm_num⟩
  · exact ⟨577, 872, 1152, by norm_num⟩
  · exact ⟨147, 1247, 1208, by norm_num⟩
  · exact ⟨1382, 1162, 59, by norm_num⟩
  · exact ⟨798, 1138, 668, by norm_num⟩
  · exact ⟨942, 689, 974, by norm_num⟩
  · exact ⟨753, 214, 1639, by norm_num⟩
  · exact ⟨182, 1162, 1263, by norm_num⟩
  · exact ⟨942, 689, 977, by norm_num⟩
  · exact ⟨333, 1138, 1138, by norm_num⟩
  · exact ⟨248, 668, 1694, by norm_num⟩
  · exact ⟨577, 872, 1162, by norm_num⟩
  · exact ⟨872, 942, 798, by norm_num⟩
  · exact ⟨872, 942, 799, by norm_num⟩
  · exact ⟨143, 1208, 1263, by norm_num⟩
  · exact ⟨753, 654, 1208, by norm_num⟩
  · exact ⟨217, 1152, 1247, by norm_num⟩
  · exact ⟨182, 1767, 668, by norm_num⟩
  · exact ⟨1138, 633, 847, by norm_num⟩
  · exact ⟨753, 1263, 603, by norm_num⟩
  · exact ⟨753, 1313, 554, by norm_num⟩
  · exact ⟨1313, 654, 654, by norm_num⟩
  · exact ⟨872, 742, 1008, by norm_num⟩
  · exact ⟨942, 847, 834, by norm_num⟩
  · exact ⟨248, 668, 1708, by norm_num⟩
  · exact ⟨798, 1138, 689, by norm_num⟩
  · exact ⟨312, 1162, 1152, by norm_num⟩
  · exact ⟨872, 1152, 603, by norm_num⟩
  · exact ⟨1313, 1263, 52, by norm_num⟩
  · exact ⟨217, 1274, 1138, by norm_num⟩
  · exact ⟨448, 974, 1208, by norm_num⟩
  · exact ⟨2, 1247, 1382, by norm_num⟩
  · exact ⟨217, 1152, 1263, by norm_num⟩
  · exact ⟨753, 1138, 742, by norm_num⟩
  · exact ⟨1313, 1208, 113, by norm_num⟩
  · exact ⟨1313, 59, 1263, by norm_num⟩
  · exact ⟨942, 847, 847, by norm_num⟩
  · exact ⟨872, 942, 823, by norm_num⟩
  · exact ⟨248, 1008, 1382, by norm_num⟩
  · exact ⟨942, 689, 1008, by norm_num⟩
  · exact ⟨1138, 1263, 239, by norm_num⟩
  · exact ⟨147, 1247, 1247, by norm_num⟩
  · exact ⟨52, 1382, 1208, by norm_num⟩
  · exact ⟨1138, 633, 872, by norm_num⟩
  · exact ⟨753, 753, 1138, by norm_num⟩
  · exact ⟨248, 654, 1743, by norm_num⟩
  · exact ⟨1313, 59, 1274, by norm_num⟩
  · exact ⟨577, 1247, 823, by norm_num⟩
  · exact ⟨872, 942, 834, by norm_num⟩
  · exact ⟨753, 1263, 633, by norm_num⟩
  · exact ⟨1138, 1263, 249, by norm_num⟩
  · exact ⟨147, 1247, 1257, by norm_num⟩
  · exact ⟨1382, 1162, 108, by norm_num⟩
  · exact ⟨238, 1263, 1152, by norm_num⟩
  · exact ⟨238, 1208, 1208, by norm_num⟩
  · exact ⟨753, 1313, 589, by norm_num⟩
  · exact ⟨1313, 654, 689, by norm_num⟩
  · exact ⟨872, 1152, 633, by norm_num⟩
  · exact ⟨942, 774, 942, by norm_num⟩
  · exact ⟨577, 1449, 633, by norm_num⟩
  · exact ⟨798, 1208, 654, by norm_num⟩
  · exact ⟨872, 942, 847, by norm_num⟩
  · exact ⟨577, 2082, 3, by norm_num⟩
  · exact ⟨238, 1263, 1162, by norm_num⟩
  · exact ⟨872, 654, 1138, by norm_num⟩
  · exact ⟨753, 1138, 774, by norm_num⟩
  · exact ⟨1743, 654, 269, by norm_num⟩
  · exact ⟨147, 1257, 1263, by norm_num⟩
  · exact ⟨753, 753, 1162, by norm_num⟩
  · exact ⟨448, 974, 1247, by norm_num⟩
  · exact ⟨753, 654, 1263, by norm_num⟩
  · exact ⟨942, 1152, 577, by norm_num⟩
  · exact ⟨942, 977, 753, by norm_num⟩
  · exact ⟨2, 977, 1694, by norm_num⟩
  · exact ⟨798, 1208, 668, by norm_num⟩
  · exact ⟨1138, 399, 1138, by norm_num⟩
  · exact ⟨872, 1152, 652, by norm_num⟩
  · exact ⟨1382, 157, 1138, by norm_num⟩
  · exact ⟨798, 1138, 742, by norm_num⟩
  · exact ⟨333, 1138, 1208, by norm_num⟩
  · exact ⟨577, 1449, 654, by norm_num⟩
  · exact ⟨753, 654, 1274, by norm_num⟩
  · exact ⟨312, 1162, 1208, by norm_num⟩
  · exact ⟨942, 1152, 589, by norm_num⟩
  · exact ⟨753, 1263, 668, by norm_num⟩
  · exact ⟨448, 974, 1263, by norm_num⟩
  · exact ⟨872, 942, 872, by norm_num⟩
  · exact ⟨1382, 1162, 143, by norm_num⟩
  · exact ⟨872, 654, 1162, by norm_num⟩
  · exact ⟨577, 974, 1138, by norm_num⟩
  · exact ⟨942, 774, 974, by norm_num⟩
  · exact ⟨52, 1382, 1257, by norm_num⟩
  · exact ⟨872, 1152, 668, by norm_num⟩
  · exact ⟨942, 774, 977, by norm_num⟩
  · exact ⟨38, 1274, 1382, by norm_num⟩
  · exact ⟨798, 1208, 689, by norm_num⟩
  · exact ⟨577, 872, 1247, by norm_num⟩
  · exact ⟨942, 1152, 603, by norm_num⟩
  · exact ⟨3, 1313, 1382, by norm_num⟩
  · exact ⟨872, 689, 1138, by norm_num⟩
  · exact ⟨1138, 424, 1138, by norm_num⟩
  · exact ⟨577, 742, 1382, by norm_num⟩
  · exact ⟨312, 1382, 1008, by norm_num⟩
  · exact ⟨577, 974, 1152, by norm_num⟩
  · exact ⟨1313, 1208, 183, by norm_num⟩
  · exact ⟨753, 1263, 689, by norm_num⟩
  · exact ⟨577, 872, 1257, by norm_num⟩
  · exact ⟨312, 1257, 1138, by norm_num⟩
  · exact ⟨52, 1382, 1274, by norm_num⟩
  · exact ⟨238, 1208, 1263, by norm_num⟩
  · exact ⟨798, 774, 1138, by norm_num⟩
  · exact ⟨1313, 424, 974, by norm_num⟩
  · exact ⟨577, 872, 1263, by norm_num⟩
  · exact ⟨1138, 633, 942, by norm_num⟩
  · exact ⟨753, 823, 1138, by norm_num⟩
  · exact ⟨577, 1449, 689, by norm_num⟩
  · exact ⟨77, 1257, 1382, by norm_num⟩
  · exact ⟨942, 977, 798, by norm_num⟩
  · exact ⟨942, 977, 799, by norm_num⟩
  · exact ⟨248, 1208, 1263, by norm_num⟩
  · exact ⟨238, 1208, 1274, by norm_num⟩
  · exact ⟨312, 1162, 1247, by norm_num⟩
  · exact ⟨2, 977, 1743, by norm_num⟩
  · exact ⟨872, 689, 1162, by norm_num⟩
  · exact ⟨942, 774, 1008, by norm_num⟩
  · exact ⟨753, 1138, 834, by norm_num⟩
  · exact ⟨798, 1274, 654, by norm_num⟩
  · exact ⟨942, 1152, 633, by norm_num⟩
  · exact ⟨753, 823, 1152, by norm_num⟩
  · exact ⟨143, 1008, 1578, by norm_num⟩
  · exact ⟨182, 1274, 1274, by norm_num⟩
  · exact ⟨942, 847, 942, by norm_num⟩
  · exact ⟨2, 2282, 448, by norm_num⟩
  · exact ⟨1313, 1263, 157, by norm_num⟩
  · exact ⟨798, 1138, 798, by norm_num⟩
  · exact ⟨798, 799, 1138, by norm_num⟩
  · exact ⟨2, 652, 2082, by norm_num⟩
  · exact ⟨217, 1257, 1263, by norm_num⟩
  · exact ⟨753, 1138, 847, by norm_num⟩
  · exact ⟨1313, 774, 652, by norm_num⟩
  · exact ⟨798, 1274, 668, by norm_num⟩
  · exact ⟨1313, 654, 774, by norm_num⟩
  · exact ⟨942, 977, 823, by norm_num⟩
  · exact ⟨3, 1578, 1162, by norm_num⟩
  · exact ⟨798, 1313, 633, by norm_num⟩
  · exact ⟨1138, 633, 974, by norm_num⟩
  · exact ⟨942, 1152, 652, by norm_num⟩
  · exact ⟨52, 1382, 1313, by norm_num⟩
  · exact ⟨1138, 633, 977, by norm_num⟩
  · exact ⟨798, 799, 1152, by norm_num⟩
  · exact ⟨1743, 493, 514, by norm_num⟩
  · exact ⟨217, 1152, 1382, by norm_num⟩
  · exact ⟨872, 742, 1138, by norm_num⟩
  · exact ⟨942, 977, 834, by norm_num⟩
  · exact ⟨217, 1274, 1263, by norm_num⟩
  · exact ⟨753, 1313, 689, by norm_num⟩

theorem chunk8 {n : ℕ}
    (h1 : 2755 < n) (h2 : n < 3006) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  interval_cases n
  · exact ⟨872, 942, 942, by norm_num⟩
  · exact ⟨17, 1162, 1578, by norm_num⟩
  · exact ⟨238, 1263, 1257, by norm_num⟩
  · exact ⟨798, 1138, 823, by norm_num⟩
  · exact ⟨1313, 1208, 239, by norm_num⟩
  · exact ⟨798, 1274, 689, by norm_num⟩
  · exact ⟨942, 1152, 668, by norm_num⟩
  · exact ⟨942, 847, 974, by norm_num⟩
  · exact ⟨238, 1263, 1263, by norm_num⟩
  · exact ⟨217, 1274, 1274, by norm_num⟩
  · exact ⟨942, 847, 977, by norm_num⟩
  · exact ⟨147, 1247, 1373, by norm_num⟩
  · exact ⟨577, 742, 1449, by norm_num⟩
  · exact ⟨942, 689, 1138, by norm_num⟩
  · exact ⟨798, 1138, 834, by norm_num⟩
  · exact ⟨238, 514, 2019, by norm_num⟩
  · exact ⟨52, 1457, 1263, by norm_num⟩
  · exact ⟨872, 654, 1247, by norm_num⟩
  · exact ⟨1313, 4, 1457, by norm_num⟩
  · exact ⟨238, 1263, 1274, by norm_num⟩
  · exact ⟨872, 742, 1162, by norm_num⟩
  · exact ⟨872, 1152, 753, by norm_num⟩
  · exact ⟨577, 2019, 182, by norm_num⟩
  · exact ⟨1138, 633, 1008, by norm_num⟩
  · exact ⟨798, 774, 1208, by norm_num⟩
  · exact ⟨77, 1247, 1457, by norm_num⟩
  · exact ⟨1382, 1162, 238, by norm_num⟩
  · exact ⟨798, 1138, 847, by norm_num⟩
  · exact ⟨753, 823, 1208, by norm_num⟩
  · exact ⟨248, 1274, 1263, by norm_num⟩
  · exact ⟨147, 1257, 1382, by norm_num⟩
  · exact ⟨217, 1257, 1313, by norm_num⟩
  · exact ⟨872, 942, 974, by norm_num⟩
  · exact ⟨872, 654, 1263, by norm_num⟩
  · exact ⟨753, 1263, 774, by norm_num⟩
  · exact ⟨872, 942, 977, by norm_num⟩
  · exact ⟨1382, 1162, 248, by norm_num⟩
  · exact ⟨942, 689, 1162, by norm_num⟩
  · exact ⟨448, 1138, 1208, by norm_num⟩
  · exact ⟨1138, 1208, 449, by norm_num⟩
  · exact ⟨248, 1274, 1274, by norm_num⟩
  · exact ⟨942, 847, 1008, by norm_num⟩
  · exact ⟨872, 1152, 774, by norm_num⟩
  · exact ⟨2, 1534, 1263, by norm_num⟩
  · exact ⟨1138, 399, 1263, by norm_num⟩
  · exact ⟨577, 1247, 977, by norm_num⟩
  · exact ⟨1382, 157, 1263, by norm_num⟩
  · exact ⟨1382, 259, 1162, by norm_num⟩
  · exact ⟨798, 1208, 798, by norm_num⟩
  · exact ⟨798, 799, 1208, by norm_num⟩
  · exact ⟨147, 577, 2082, by norm_num⟩
  · exact ⟨52, 1382, 1373, by norm_num⟩
  · exact ⟨798, 1138, 872, by norm_num⟩
  · exact ⟨1138, 424, 1247, by norm_num⟩
  · exact ⟨1382, 774, 654, by norm_num⟩
  · exact ⟨1138, 399, 1274, by norm_num⟩
  · exact ⟨147, 1457, 1208, by norm_num⟩
  · exact ⟨1382, 157, 1274, by norm_num⟩
  · exact ⟨577, 974, 1263, by norm_num⟩
  · exact ⟨753, 1263, 799, by norm_num⟩
  · exact ⟨312, 1257, 1247, by norm_num⟩
  · exact ⟨2, 2017, 798, by norm_num⟩
  · exact ⟨448, 1208, 1162, by norm_num⟩
  · exact ⟨1138, 1208, 473, by norm_num⟩
  · exact ⟨143, 1988, 689, by norm_num⟩
  · exact ⟨1313, 59, 1449, by norm_num⟩
  · exact ⟨872, 942, 1008, by norm_num⟩
  · exact ⟨872, 1152, 799, by norm_num⟩
  · exact ⟨872, 689, 1263, by norm_num⟩
  · exact ⟨1138, 424, 1263, by norm_num⟩
  · exact ⟨312, 1257, 1257, by norm_num⟩
  · exact ⟨2, 1247, 1578, by norm_num⟩
  · exact ⟨238, 1208, 1382, by norm_num⟩
  · exact ⟨798, 1208, 823, by norm_num⟩
  · exact ⟨217, 974, 1639, by norm_num⟩
  · exact ⟨577, 872, 1382, by norm_num⟩
  · exact ⟨577, 1247, 1008, by norm_num⟩
  · exact ⟨753, 1138, 942, by norm_num⟩
  · exact ⟨248, 1008, 1578, by norm_num⟩
  · exact ⟨798, 774, 1263, by norm_num⟩
  · exact ⟨942, 1152, 742, by norm_num⟩
  · exact ⟨2, 1257, 1578, by norm_num⟩
  · exact ⟨143, 1313, 1382, by norm_num⟩
  · exact ⟨942, 689, 1208, by norm_num⟩
  · exact ⟨798, 1208, 834, by norm_num⟩
  · exact ⟨577, 2082, 182, by norm_num⟩
  · exact ⟨7, 1257, 1578, by norm_num⟩
  · exact ⟨448, 1138, 1257, by norm_num⟩
  · exact ⟨798, 799, 1247, by norm_num⟩
  · exact ⟨1313, 269, 1263, by norm_num⟩
  · exact ⟨798, 774, 1274, by norm_num⟩
  · exact ⟨872, 1152, 823, by norm_num⟩
  · exact ⟨2, 1694, 1152, by norm_num⟩
  · exact ⟨448, 1138, 1263, by norm_num⟩
  · exact ⟨753, 1263, 834, by norm_num⟩
  · exact ⟨147, 1247, 1457, by norm_num⟩
  · exact ⟨1382, 157, 1313, by norm_num⟩
  · exact ⟨798, 1208, 847, by norm_num⟩
  · exact ⟨942, 774, 1138, by norm_num⟩
  · exact ⟨3, 1578, 1274, by norm_num⟩
  · exact ⟨1313, 269, 1274, by norm_num⟩
  · exact ⟨217, 217, 2423, by norm_num⟩
  · exact ⟨872, 1152, 834, by norm_num⟩
  · exact ⟨7, 1274, 1578, by norm_num⟩
  · exact ⟨1138, 1208, 514, by norm_num⟩
  · exact ⟨942, 977, 942, by norm_num⟩
  · exact ⟨577, 2082, 203, by norm_num⟩
  · exact ⟨448, 1263, 1152, by norm_num⟩
  · exact ⟨448, 1208, 1208, by norm_num⟩
  · exact ⟨753, 1138, 974, by norm_num⟩
  · exact ⟨942, 157, 1767, by norm_num⟩
  · exact ⟨147, 1457, 1263, by norm_num⟩
  · exact ⟨753, 1138, 977, by norm_num⟩
  · exact ⟨1743, 493, 633, by norm_num⟩
  · exact ⟨798, 1274, 798, by norm_num⟩
  · exact ⟨872, 1152, 847, by norm_num⟩
  · exact ⟨52, 2152, 668, by norm_num⟩
  · exact ⟨448, 1263, 1162, by norm_num⟩
  · exact ⟨1138, 1263, 473, by norm_num⟩
  · exact ⟨1138, 424, 1313, by norm_num⟩
  · exact ⟨798, 59, 2019, by norm_num⟩
  · exact ⟨872, 742, 1263, by norm_num⟩
  · exact ⟨798, 1138, 942, by norm_num⟩
  · exact ⟨753, 753, 1373, by norm_num⟩
  · exact ⟨798, 1449, 633, by norm_num⟩
  · exact ⟨143, 774, 1964, by norm_num⟩
  · exact ⟨312, 1257, 1313, by norm_num⟩
  · exact ⟨238, 1263, 1382, by norm_num⟩
  · exact ⟨448, 1274, 1162, by norm_num⟩
  · exact ⟨798, 774, 1313, by norm_num⟩
  · exact ⟨1313, 774, 799, by norm_num⟩
  · exact ⟨17, 1162, 1708, by norm_num⟩
  · exact ⟨942, 689, 1257, by norm_num⟩
  · exact ⟨753, 823, 1313, by norm_num⟩
  · exact ⟨38, 1274, 1578, by norm_num⟩
  · exact ⟨798, 1404, 689, by norm_num⟩
  · exact ⟨942, 1152, 798, by norm_num⟩
  · exact ⟨942, 977, 974, by norm_num⟩
  · exact ⟨942, 689, 1263, by norm_num⟩
  · exact ⟨798, 1274, 823, by norm_num⟩
  · exact ⟨942, 977, 977, by norm_num⟩
  · exact ⟨577, 742, 1578, by norm_num⟩
  · exact ⟨1313, 1008, 577, by norm_num⟩
  · exact ⟨753, 1138, 1008, by norm_num⟩
  · exact ⟨1138, 1208, 554, by norm_num⟩
  · exact ⟨798, 1449, 654, by norm_num⟩
  · exact ⟨312, 1382, 1208, by norm_num⟩
  · exact ⟨448, 1208, 1247, by norm_num⟩
  · exact ⟨248, 1274, 1382, by norm_num⟩
  · exact ⟨942, 689, 1274, by norm_num⟩
  · exact ⟨798, 1274, 834, by norm_num⟩
  · exact ⟨77, 1457, 1373, by norm_num⟩
  · exact ⟨872, 654, 1382, by norm_num⟩
  · exact ⟨1138, 633, 1138, by norm_num⟩
  · exact ⟨798, 1138, 974, by norm_num⟩
  · exact ⟨1743, 654, 514, by norm_num⟩
  · exact ⟨1382, 157, 1373, by norm_num⟩
  · exact ⟨798, 1138, 977, by norm_num⟩
  · exact ⟨217, 974, 1723, by norm_num⟩
  · exact ⟨1138, 1263, 514, by norm_num⟩
  · exact ⟨238, 1404, 1274, by norm_num⟩
  · exact ⟨942, 1152, 823, by norm_num⟩
  · exact ⟨2, 1534, 1382, by norm_num⟩
  · exact ⟨448, 1208, 1263, by norm_num⟩
  · exact ⟨1313, 633, 974, by norm_num⟩
  · exact ⟨1313, 774, 834, by norm_num⟩
  · exact ⟨182, 1162, 1578, by norm_num⟩
  · exact ⟨1138, 633, 1152, by norm_num⟩
  · exact ⟨942, 774, 1208, by norm_num⟩
  · exact ⟨1743, 493, 689, by norm_num⟩
  · exact ⟨248, 1274, 1404, by norm_num⟩
  · exact ⟨942, 977, 1008, by norm_num⟩
  · exact ⟨942, 1152, 834, by norm_num⟩
  · exact ⟨38, 1313, 1578, by norm_num⟩
  · exact ⟨448, 1208, 1274, by norm_num⟩
  · exact ⟨17, 1457, 1457, by norm_num⟩
  · exact ⟨2, 942, 1988, by norm_num⟩
  · exact ⟨1138, 633, 1162, by norm_num⟩
  · exact ⟨798, 1313, 823, by norm_num⟩
  · exact ⟨1138, 1208, 589, by norm_num⟩
  · exact ⟨1382, 977, 577, by norm_num⟩
  · exact ⟨7, 2107, 823, by norm_num⟩
  · exact ⟨753, 1313, 872, by norm_num⟩
  · exact ⟨52, 1624, 1263, by norm_num⟩
  · exact ⟨217, 1274, 1449, by norm_num⟩
  · exact ⟨942, 847, 1152, by norm_num⟩
  · exact ⟨312, 1257, 1373, by norm_num⟩
  · exact ⟨248, 1313, 1382, by norm_num⟩
  · exact ⟨798, 1138, 1008, by norm_num⟩
  · exact ⟨798, 1313, 834, by norm_num⟩
  · exact ⟨17, 1162, 1767, by norm_num⟩
  · exact ⟨217, 1152, 1578, by norm_num⟩
  · exact ⟨798, 1208, 942, by norm_num⟩
  · exact ⟨1138, 1208, 603, by norm_num⟩
  · exact ⟨52, 1449, 1449, by norm_num⟩
  · exact ⟨942, 847, 1162, by norm_num⟩
  · exact ⟨872, 942, 1138, by norm_num⟩
  · exact ⟨2, 1257, 1694, by norm_num⟩
  · exact ⟨1313, 633, 1008, by norm_num⟩
  · exact ⟨1138, 1263, 554, by norm_num⟩
  · exact ⟨18, 1404, 1534, by norm_num⟩
  · exact ⟨312, 1382, 1263, by norm_num⟩
  · exact ⟨448, 1263, 1247, by norm_num⟩
  · exact ⟨1313, 774, 872, by norm_num⟩
  · exact ⟨143, 798, 2019, by norm_num⟩
  · exact ⟨753, 514, 1694, by norm_num⟩
  · exact ⟨577, 1247, 1138, by norm_num⟩
  · exact ⟨942, 774, 1247, by norm_num⟩
  · exact ⟨1313, 269, 1382, by norm_num⟩
  · exact ⟨248, 1313, 1404, by norm_num⟩
  · exact ⟨872, 942, 1152, by norm_num⟩
  · exact ⟨2, 1257, 1708, by norm_num⟩
  · exact ⟨448, 1263, 1257, by norm_num⟩
  · exact ⟨448, 1274, 1247, by norm_num⟩
  · exact ⟨1313, 823, 834, by norm_num⟩
  · exact ⟨248, 1274, 1449, by norm_num⟩
  · exact ⟨147, 1247, 1578, by norm_num⟩
  · exact ⟨942, 774, 1257, by norm_num⟩
  · exact ⟨448, 1263, 1263, by norm_num⟩
  · exact ⟨1313, 654, 1008, by norm_num⟩
  · exact ⟨872, 942, 1162, by norm_num⟩
  · exact ⟨147, 1457, 1373, by norm_num⟩
  · exact ⟨1138, 1263, 577, by norm_num⟩
  · exact ⟨1138, 633, 1208, by norm_num⟩
  · exact ⟨798, 1208, 974, by norm_num⟩
  · exact ⟨52, 847, 2082, by norm_num⟩
  · exact ⟨147, 1257, 1578, by norm_num⟩
  · exact ⟨798, 1208, 977, by norm_num⟩
  · exact ⟨1313, 424, 1247, by norm_num⟩
  · exact ⟨448, 1263, 1274, by norm_num⟩
  · exact ⟨577, 1247, 1162, by norm_num⟩
  · exact ⟨872, 742, 1373, by norm_num⟩
  · exact ⟨1382, 157, 1449, by norm_num⟩
  · exact ⟨1313, 1008, 668, by norm_num⟩
  · exact ⟨753, 1263, 974, by norm_num⟩
  · exact ⟨77, 1457, 1457, by norm_num⟩
  · exact ⟨1382, 977, 633, by norm_num⟩
  · exact ⟨753, 1263, 977, by norm_num⟩
  · exact ⟨1313, 368, 1313, by norm_num⟩
  · exact ⟨143, 1578, 1274, by norm_num⟩
  · exact ⟨448, 1274, 1274, by norm_num⟩
  · exact ⟨942, 847, 1208, by norm_num⟩
  · exact ⟨872, 1152, 974, by norm_num⟩
  · exact ⟨1313, 1578, 108, by norm_num⟩
  · exact ⟨1138, 1208, 654, by norm_num⟩
  · exact ⟨872, 1152, 977, by norm_num⟩
  · exact ⟨2, 1257, 1743, by norm_num⟩
  · exact ⟨1382, 774, 847, by norm_num⟩
  · exact ⟨1138, 1263, 603, by norm_num⟩
  · exact ⟨333, 1138, 1534, by norm_num⟩

/-- Finite range `1005 < n < 3006`,
assembled from the eight chunks.
Explicitly non-progress. -/
theorem finite_range {n : ℕ}
    (h1 : 1005 < n) (h2 : n < 3006) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime := by
  by_cases h : n < 1256
  · exact chunk1 h1 h
  by_cases h1b : n < 1506
  · exact chunk2 (by omega) h1b
  by_cases h2b : n < 1756
  · exact chunk3 (by omega) h2b
  by_cases h3b : n < 2006
  · exact chunk4 (by omega) h3b
  by_cases h4 : n < 2256
  · exact chunk5 (by omega) h4
  by_cases h5 : n < 2506
  · exact chunk6 (by omega) h5
  by_cases h6 : n < 2756
  · exact chunk7 (by omega) h6
  · exact chunk8 (by omega) h2

/-- The stated step, restricted to
`n < 3006`. Explicitly non-progress. -/
theorem h2_subcase (n : ℕ)
    (_h5 : 5 < n) (h1005 : 1005 < n)
    (h3006 : n < 3006) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧
      (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧
      (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧
      (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧
      (6 * z + 5).Prime :=
  finite_range h1005 h3006

#print axioms criterion
#print axioms necessary
#print axioms chunk1
#print axioms chunk8
#print axioms finite_range
#print axioms h2_subcase

end OeisA230194
