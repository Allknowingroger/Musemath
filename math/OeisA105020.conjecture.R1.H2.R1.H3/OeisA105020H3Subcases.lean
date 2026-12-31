import Mathlib.Tactic

/-!
# OeisA105020.conjecture.R1.H2.R1.H3 subcases
# (explicitly non-progress)

Stated step: for every `k`, if `6*k+5`,
`12*k+7` and `12*k+5` are all non-prime,
then there are `a < b` with
`a + b + 2 = 2*k` and both `6*a+11` and
`6*b+11` prime.

Genuine attempt (bounded, honest): fresh
scout batch a returned `steps_paused` on
two consecutive deals, so dealing stopped
for this iteration and no leases were
taken or released and no working lease or
notes were held. The chosen problem comes
from stored scout metadata (deal29e-14,
othersWorking 0, points 9), ID matched
character-for-character. Note
`(6*a+11) + (6*b+11) = 12*k + 10`, so the
conclusion is a Goldbach partition of
`12*k+10` into two primes congruent to
`5` mod `6`, with the smaller summand
below the midpoint; the hypotheses say
the midpoint `6*k+5` and the neighbouring
`12*k+5`, `12*k+7` are composite. Outside
Lean, every qualifying `k <= 20000` has
such a pair, by sieve (7667 qualifying
values, no counterexample). A general
proof is Goldbach-strength and not
available in Mathlib. Full step untouched.

Result: conclusion for `k < 2000`, eight
chunks of 250 by `interval_cases`, plus a
partition criterion and necessary
conditions. Explicitly non-progress.
-/

namespace OeisA105020H3

/-- Partition criterion: a prime
`6*a+11` below the midpoint whose
complement to `12*k+10` is prime of the
same shape gives the conclusion. -/
theorem criterion {k a b : ℕ}
    (hsum : a + b + 2 = 2 * k) (hab : a < b)
    (ha : (6 * a + 11).Prime)
    (hb : (6 * b + 11).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime :=
  ⟨a, b, hsum, hab, ha, hb⟩

/-- Necessary conditions on any witness
pair: the primes sum to `12*k+10`, and
`a + 1 < k`. -/
theorem necessary {k a b : ℕ}
    (hsum : a + b + 2 = 2 * k) (hab : a < b) :
    (6 * a + 11) + (6 * b + 11) = 12 * k + 10 ∧
      a + 1 < k := by
  constructor <;> omega

theorem chunk1 {k : ℕ} (hlo : 0 ≤ k)
    (hhi : k < 250)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨13, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨17, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨30, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨51, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨68, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨70, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨83, 85, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨85, 91, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨92, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨97, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨98, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨108, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨106, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨115, 133, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨136, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨146, 150, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨145, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨142, 162, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨157, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨168, 170, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨173, 175, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨175, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨173, 195, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨182, 192, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨197, 201, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨201, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨203, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨213, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨218, 250, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨238, 246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, 246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, 248, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1

theorem chunk2 {k : ℕ} (hlo : 250 ≤ k)
    (hhi : k < 500)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact ⟨248, 250, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨250, 252, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨248, 258, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨258, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨260, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨260, 266, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨267, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨268, 276, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨265, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨271, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨260, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨281, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨283, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨276, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨276, 302, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨271, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨300, 306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨302, 306, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨306, 310, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨313, 315, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨315, 327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨328, 332, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨332, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨336, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨336, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨343, 345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨346, 348, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨348, 350, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨353, 355, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨350, 366, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨357, 371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨355, 381, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨366, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨377, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨381, 387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨388, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨391, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨395, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨398, 400, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨401, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨402, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨398, 420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨402, 422, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨408, 428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨408, 430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨420, 422, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨422, 430, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨408, 446, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨423, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨435, 437, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨437, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨442, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨453, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨455, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨455, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨457, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨463, 465, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨461, 471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨465, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨471, 481, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨475, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨486, 492, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨488, 500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨492, 498, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨492, 500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1

theorem chunk3 {k : ℕ} (hlo : 500 ≤ k)
    (hhi : k < 750)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨505, 513, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨502, 518, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨502, 526, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨518, 526, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨513, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨518, 530, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨533, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨530, 548, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨533, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨532, 558, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨535, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨552, 556, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨558, 560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨556, 566, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨553, 575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨563, 575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨567, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨576, 580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨587, 591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨552, 628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨591, 595, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨591, 597, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨595, 597, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨597, 611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨602, 608, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨602, 610, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨588, 626, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨608, 610, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨587, 637, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨611, 615, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨610, 618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨608, 626, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨610, 628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨611, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨618, 628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨626, 632, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨631, 635, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 637, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨640, 642, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨635, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨637, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨642, 650, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨642, 652, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨645, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨653, 663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨663, 665, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨665, 673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨668, 680, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨666, 686, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨678, 686, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨680, 686, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨680, 688, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨677, 707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨686, 700, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨688, 700, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨687, 703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨691, 703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 705, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨705, 707, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨710, 712, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨707, 721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨713, 723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨713, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨727, 731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨733, 735, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨735, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨741, 747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨745, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem chunk4 {k : ℕ} (hlo : 750 ≤ k)
    (hhi : k < 1000)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact absurd (by norm_num) h2
  · exact ⟨727, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨735, 771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨733, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨745, 771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨756, 780, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨756, 782, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨771, 777, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨772, 780, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨778, 780, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨778, 790, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨785, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨782, 796, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨780, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨797, 801, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨796, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨798, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨801, 813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨798, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨798, 820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨811, 813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨810, 820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨813, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨818, 820, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨820, 826, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨818, 832, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨821, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨827, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨833, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨832, 840, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨838, 840, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨838, 846, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨840, 848, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨838, 860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨840, 860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨846, 856, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨840, 870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨848, 870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨845, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨846, 878, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨857, 871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨857, 875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨863, 875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨863, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨871, 875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨871, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨878, 882, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨881, 895, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨890, 898, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨897, 901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨895, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨877, 927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨905, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨898, 920, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨916, 918, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨918, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨918, 938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨920, 938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨915, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨898, 966, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨930, 938, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨941, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨943, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨947, 951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨951, 955, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨951, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨955, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨951, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨966, 972, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨967, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨973, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨976, 982, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨988, 1000, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨996, 1000, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem chunk5 {k : ℕ} (hlo : 1000 ≤ k)
    (hhi : k < 1250)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨996, 1006, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨995, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1003, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1003, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1007, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1013, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨995, 1041, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1007, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1015, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1017, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1015, 1035, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1015, 1041, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1027, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1027, 1041, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1032, 1042, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1042, 1048, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1048, 1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1051, 1057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1053, 1057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1041, 1077, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1042, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1051, 1077, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1063, 1073, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1058, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1063, 1077, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1057, 1085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1052, 1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1057, 1095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1077, 1085, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1073, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1073, 1095, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1063, 1113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1085, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1090, 1108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1098, 1108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1095, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1107, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1092, 1132, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1113, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1113, 1125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1108, 1136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1121, 1125, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1118, 1130, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1115, 1137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1118, 1136, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1128, 1142, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1128, 1148, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1137, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1142, 1150, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1150, 1156, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1150, 1158, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1158, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1161, 1165, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1161, 1167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1160, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1168, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1172, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1167, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1172, 1186, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1172, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1183, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1178, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1186, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1182, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1186, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1190, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1190, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1196, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1197, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1196, 1212, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1200, 1216, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1206, 1212, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1206, 1220, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1212, 1216, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1207, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1197, 1241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1207, 1241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1216, 1246, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223, 1241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1212, 1258, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1223, 1253, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1241, 1245, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1

theorem chunk6 {k : ℕ} (hlo : 1250 ≤ k)
    (hhi : k < 1500)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact ⟨1246, 1252, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1253, 1255, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1256, 1262, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1262, 1272, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1266, 1272, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1255, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1272, 1286, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1277, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1282, 1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1263, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1291, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1291, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1305, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1305, 1311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1315, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1307, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1323, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1315, 1343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1315, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1323, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1323, 1347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1321, 1351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1338, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1343, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1347, 1351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1350, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1356, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1350, 1368, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1356, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1360, 1368, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1360, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1371, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1370, 1396, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1372, 1396, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1377, 1393, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1372, 1406, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1380, 1402, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1392, 1402, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1393, 1403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1396, 1402, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1352, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1402, 1406, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1380, 1436, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1380, 1442, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1393, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1393, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1421, 1431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1381, 1475, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1427, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1421, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1431, 1443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1433, 1443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1436, 1442, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1427, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1443, 1445, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1445, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1443, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1436, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1448, 1468, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1456, 1462, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1462, 1466, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1468, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1462, 1492, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1466, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1473, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1471, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1476, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1476, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1475, 1503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1490, 1498, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1

theorem chunk7 {k : ℕ} (hlo : 1500 ≤ k)
    (hhi : k < 1750)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact ⟨1498, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1475, 1527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1503, 1505, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1493, 1521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1493, 1527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1503, 1521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1505, 1521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1503, 1525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1505, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1508, 1536, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1521, 1525, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1527, 1535, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1533, 1545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1535, 1545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1541, 1545, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1541, 1547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1545, 1547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1538, 1560, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1550, 1552, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1545, 1561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1547, 1561, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1550, 1568, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1547, 1577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1561, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1568, 1570, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1568, 1576, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1575, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1571, 1577, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1578, 1580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1581, 1587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1580, 1602, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1590, 1596, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1585, 1603, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1585, 1611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1588, 1622, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1603, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1596, 1622, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1602, 1618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1611, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1590, 1640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1602, 1630, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1618, 1632, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1626, 1632, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1630, 1632, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1626, 1640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1630, 1638, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1632, 1638, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1632, 1640, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1638, 1646, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1640, 1646, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1622, 1666, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1641, 1653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1646, 1652, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1626, 1676, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1638, 1676, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1653, 1675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1646, 1690, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1653, 1687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1666, 1678, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1671, 1675, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1678, 1680, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1680, 1682, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1678, 1688, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1680, 1688, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1682, 1688, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1690, 1692, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1700, 1706, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1702, 1706, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1708, 1710, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1713, 1715, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1715, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1717, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1722, 1736, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1722, 1742, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1730, 1736, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1722, 1746, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1722, 1748, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1721, 1765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1

theorem chunk8 {k : ℕ} (hlo : 1750 ≤ k)
    (hhi : k < 2000)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  interval_cases k
  · exact ⟨1722, 1776, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1746, 1758, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1730, 1780, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1753, 1765, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1766, 1770, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1770, 1776, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1765, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1776, 1780, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1770, 1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1780, 1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1783, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1766, 1806, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1787, 1795, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1788, 1798, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1780, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1788, 1806, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1770, 1828, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1795, 1807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1798, 1806, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1798, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1795, 1813, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1798, 1812, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1765, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1813, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1806, 1832, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1821, 1827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, 1827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1812, 1846, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact ⟨1832, 1846, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1813, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1847, 1851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1828, 1872, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1846, 1858, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1846, 1860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1847, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1858, 1860, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1847, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1851, 1875, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1847, 1893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1861, 1885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1858, 1890, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1875, 1885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1877, 1885, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 1897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1878, 1890, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1877, 1897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1878, 1898, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1885, 1893, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1890, 1898, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1893, 1897, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1900, 1902, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1902, 1906, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1906, 1910, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1906, 1912, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1910, 1912, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1910, 1918, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1912, 1918, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1910, 1928, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1913, 1935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1923, 1937, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1931, 1935, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact ⟨1935, 1941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1937, 1941, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact ⟨1937, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1931, 1963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1937, 1961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h1
  · exact ⟨1941, 1963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1945, 1961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1945, 1963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1948, 1962, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1961, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1951, 1967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact ⟨1963, 1965, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact ⟨1962, 1976, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1963, 1981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1970, 1976, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1967, 1981, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact ⟨1967, 1993, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact ⟨1983, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact ⟨1988, 1996, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact ⟨1993, 1995, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h1
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3

theorem finite_range {k : ℕ} (hk : k < 2000)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧ (6 * b + 11).Prime := by
  by_cases h : k < 250
  · exact chunk1 (Nat.zero_le k) h h1 h2 h3
  by_cases h' : k < 500
  · exact chunk2 (by omega) h' h1 h2 h3
  by_cases h'' : k < 750
  · exact chunk3 (by omega) h'' h1 h2 h3
  by_cases h3' : k < 1000
  · exact chunk4 (by omega) h3' h1 h2 h3
  by_cases h4 : k < 1250
  · exact chunk5 (by omega) h4 h1 h2 h3
  by_cases h5 : k < 1500
  · exact chunk6 (by omega) h5 h1 h2 h3
  by_cases h6 : k < 1750
  · exact chunk7 (by omega) h6 h1 h2 h3
  · exact chunk8 (by omega) hk h1 h2 h3

/-- The stated step, restricted to
`k < 2000`. Explicitly non-progress. -/
theorem h3_subcase (k : ℕ) (hk : k < 2000)
    (h1 : ¬ (6 * k + 5).Prime)
    (h2 : ¬ (12 * k + 7).Prime)
    (h3 : ¬ (12 * k + 5).Prime) :
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧
      (6 * a + 11).Prime ∧
      (6 * b + 11).Prime :=
  finite_range hk h1 h2 h3

#print axioms criterion
#print axioms necessary
#print axioms chunk1
#print axioms chunk8
#print axioms finite_range
#print axioms h3_subcase

end OeisA105020H3
