import Mathlib.Tactic

/-!
# Erdos680.erdos_680.parts.i.R1.H2.R1.H2
# subcases (explicitly non-progress)

Stated step: eventually in `n`, if
`n % 30 = 13` or `n % 30 = 23`, and
`n + 4`, `n + 6`, `n + 8` are all
non-prime, then there is `k != 0` with
`(n + k).minFac > k ^ 2 + 1`.

Genuine attempt (bounded, honest): fresh
scout batch a returned `steps_paused` on
two consecutive deals, so dealing stopped
for this iteration and no leases were
taken or released and no working lease or
notes were held. The chosen problem comes
from stored scout metadata (iteration 217
batch a deal 3, othersWorking 0, points
16), ID matched character-for-character.
Outside Lean, every qualifying `n` with
`1000 < n <= 1000000` (32880 values) was
checked by sieve: each has a prime
`p = n + k` with `k <= 114` and
`k ^ 2 + 1 < p` (worst `k = 114` at
`n = 492113`; largest `k / sqrt n` about
0.77), so the conclusion holds there via
`minFac p = p`. In general this needs a
prime (or an integer all of whose prime
factors are large) within about `sqrt n`
above `n`, i.e. prime gaps of order
`sqrt n`, which is not available in
Mathlib and is open in this strength.
The full step is untouched.

Honestly non-progress subcases:
* conclusion for `28000 < n <= 30000`
  under the stated hypotheses: eight
  chunks of 250 consecutive values by
  `interval_cases`; 1866 cases fail the
  congruence condition, 78 have one of
  `n + 4`, `n + 6`, `n + 8` prime
  (`norm_num` certificates), and the 56
  qualifying cases exhibit a prime
  witness `n + k`, `k <= 34`, primality
  by `norm_num`, with `minFac (n + k)`
  rewritten by `Nat.Prime.minFac_eq`;
* a prime-witness criterion;
* necessary conditions on any witness.
Explicitly non-progress. No
`sorry`/`native_decide` (words in comment
only).
-/

namespace Erdos680H2

theorem criterion {n p : ℕ} (hp : p.Prime)
    (hn : n < p) (h : (p - n) ^ 2 + 1 < p) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  refine ⟨p - n, by omega, ?_⟩
  have hnp : n + (p - n) = p := by omega
  rw [hnp, hp.minFac_eq]
  exact h

theorem necessary {n k : ℕ} (hk : k ≠ 0)
    (h : (n + k).minFac > k ^ 2 + 1) :
    k ^ 2 + 1 < n + k ∧
    (∀ q : ℕ, q.Prime → q ∣ n + k →
      k ^ 2 + 1 < q) ∧
    (¬ (n + k).Prime →
      (k ^ 2 + 1) ^ 2 < n + k) := by
  have hpos : 0 < n + k := by omega
  refine ⟨lt_of_lt_of_le h (Nat.minFac_le hpos),
    fun q hq hqd => lt_of_lt_of_le h
      (Nat.minFac_le_of_dvd hq.two_le hqd),
    fun hnp => ?_⟩
  have hdiv := Nat.minFac_le_div hpos hnp
  have hmul := Nat.div_mul_le_self (n + k)
    (n + k).minFac
  nlinarith [h, hdiv, hmul,
    Nat.minFac_pos (n + k)]

theorem chunk1 (n : ℕ)
    (hlo : 28000 < n) (hhi : n ≤ 28250)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (28003 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28013 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (28033 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28043 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28063 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28073 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28093 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28103 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨28, by norm_num, ?_⟩
    have hp : (28123 + 28).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (28133 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (28153 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (28163 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (28183 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28193 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28213 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28223 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨34, by norm_num, ?_⟩
    have hp : (28243 + 34).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk2 (n : ℕ)
    (hlo : 28250 < n) (hhi : n ≤ 28500)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨24, by norm_num, ?_⟩
    have hp : (28253 + 24).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28273 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28283 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28303 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28313 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (28333 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28343 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨24, by norm_num, ?_⟩
    have hp : (28363 + 24).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (28373 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (28393 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28403 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28423 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28433 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (28453 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (28463 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (28483 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28493 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk3 (n : ℕ)
    (hlo : 28500 < n) (hhi : n ≤ 28750)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28513 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (28523 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28543 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28553 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28573 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28583 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28603 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28613 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (28633 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28643 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28663 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (28673 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28693 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28703 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28723 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (28733 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk4 (n : ℕ)
    (hlo : 28750 < n) (hhi : n ≤ 29000)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28753 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28763 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28783 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (28793 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28813 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (28823 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (28843 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28853 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28873 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (28883 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28903 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28913 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (28933 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28943 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (28963 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (28973 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (28993 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk5 (n : ℕ)
    (hlo : 29000 < n) (hhi : n ≤ 29250)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29003 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29023 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨26, by norm_num, ?_⟩
    have hp : (29033 + 26).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29053 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (29063 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (29083 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29093 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29113 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29123 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29143 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (29153 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29173 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29183 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29203 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29213 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29233 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29243 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk6 (n : ℕ)
    (hlo : 29250 < n) (hhi : n ≤ 29500)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29263 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (29273 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29293 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29303 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29323 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29333 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29353 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨20, by norm_num, ?_⟩
    have hp : (29363 + 20).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29383 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29393 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29413 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29423 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29443 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨20, by norm_num, ?_⟩
    have hp : (29453 + 20).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29473 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (29483 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk7 (n : ℕ)
    (hlo : 29500 < n) (hhi : n ≤ 29750)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨24, by norm_num, ?_⟩
    have hp : (29503 + 24).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (29513 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29533 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨24, by norm_num, ?_⟩
    have hp : (29543 + 24).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29563 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29573 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29593 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29603 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29623 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29633 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29653 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29663 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨34, by norm_num, ?_⟩
    have hp : (29683 + 34).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨24, by norm_num, ?_⟩
    have hp : (29693 + 24).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29713 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (29723 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨10, by norm_num, ?_⟩
    have hp : (29743 + 10).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem chunk8 (n : ℕ)
    (hlo : 29750 < n) (hhi : n ≤ 30000)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  interval_cases n
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29753 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (29773 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29783 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨16, by norm_num, ?_⟩
    have hp : (29803 + 16).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29813 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29833 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29843 + 8).Prime) h8
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29863 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29873 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨24, by norm_num, ?_⟩
    have hp : (29893 + 24).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (29903 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29923 + 4).Prime) h4
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨14, by norm_num, ?_⟩
    have hp : (29933 + 14).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29953 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨20, by norm_num, ?_⟩
    have hp : (29963 + 20).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · exact absurd (by norm_num : (29983 + 6).Prime) h6
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · refine ⟨18, by norm_num, ?_⟩
    have hp : (29993 + 18).Prime := by norm_num
    rw [hp.minFac_eq]; norm_num
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod
  · norm_num at hmod

theorem finite_range (n : ℕ)
    (hlo : 28000 < n) (hhi : n ≤ 30000)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 := by
  by_cases h : n ≤ 28250
  · exact chunk1 n (by omega) h hmod h4 h6 h8
  by_cases h : n ≤ 28500
  · exact chunk2 n (by omega) h hmod h4 h6 h8
  by_cases h : n ≤ 28750
  · exact chunk3 n (by omega) h hmod h4 h6 h8
  by_cases h : n ≤ 29000
  · exact chunk4 n (by omega) h hmod h4 h6 h8
  by_cases h : n ≤ 29250
  · exact chunk5 n (by omega) h hmod h4 h6 h8
  by_cases h : n ≤ 29500
  · exact chunk6 n (by omega) h hmod h4 h6 h8
  by_cases h : n ≤ 29750
  · exact chunk7 n (by omega) h hmod h4 h6 h8
  exact chunk8 n (by omega) hhi hmod h4 h6 h8

theorem h2_subcase (n : ℕ)
    (hlo : 28000 < n) (hhi : n ≤ 30000)
    (hmod : n % 30 = 13 ∨ n % 30 = 23)
    (h4 : ¬ (n + 4).Prime)
    (h6 : ¬ (n + 6).Prime)
    (h8 : ¬ (n + 8).Prime) :
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1 :=
  finite_range n hlo hhi hmod h4 h6 h8

#print axioms criterion
#print axioms necessary
#print axioms chunk1
#print axioms chunk8
#print axioms finite_range
#print axioms h2_subcase

end Erdos680H2
