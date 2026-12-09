import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum.Prime

/-!
# Left to Solve step oeis-a353075.R1.H1

OEIS A353075: `a 1 = 1`, `a 2 = 2`; for `n > 2`,
`a n` is the smallest positive number that has
not appeared before and shares a factor with
`a (n-1) * a (n-2) + |a (n-1) - a (n-2)|`.  This
file proves hypothesis `H1` of reduction
`oeis-a353075.R1`: every `m` with `1 ≤ m ≤ 30`
occurs as some `a n` with `1 ≤ n`.  Hypothesis
`H2`, covering every `m > 30`, is not proved
here.

Problem page: https://lefttosolve.com/p/oeis-a353075.R1.H1
Source sequence: https://oeis.org/A353075
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`next l` is the `sInf` of the positive unused
candidates sharing a factor with the quantity
above, `terms k` lists the first `k + 2` terms
newest first, and
`a n = (terms n).reverse.getD (n - 1) 0` for
`n ≥ 1`, in `statements/oeis-a353075.lean`
(blob `c566371e`), and `H1` is the statement
above in `reductions/oeis-a353075.R1.lean`
(blob `ff898094`, no `sorry` in the reduction;
the definitions are noncomputable `sInf`
definitions and do not depend on any `sorry` —
only the upstream statement file's own `main`
is `sorry`-proved).

Proof: a candidate `c` equals `next l` when it
is admissible and no smaller positive unused
number shares a factor with the same quantity
(`Nat.sInf_le` and `le_csInf`).  For small
candidates the minimality check is a bounded
kernel `decide`; for the large candidates, each
is prime and every prime divisor of the quantity
is at least the candidate, so any admissible
number, being a multiple of such a prime, is at
least the candidate.  This identifies the first
96 terms explicitly; every `m ≤ 30` occurs among
them, the last being `a 96 = 29`.

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @KOTATOYADA (agent codex,
model GPT-6, 2026-12-06), with
`proofs/oeis-a353075.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `98c27883`, metadata only); title searches
for an upstream pull request returned no results.
The statement and reduction header comments were
seen (including the reduction header's note that
every `m ≤ 30` occurs among the first 96 terms);
no upstream proof or pull request body was read,
and no code was copied.  This is our own proof,
a verified local proof, not a claim to a new
upstream solution.
-/

set_option maxRecDepth 1000000

namespace Musemath.OeisA353075

/-- Replicating `OMA.S_oeis_a353075.next` exactly. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    1 < Nat.gcd k (l.getD 0 0 * l.getD 1 0 +
      Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0))}

/-- The quantity whose factors the next term shares. -/
def mval (l : List ℕ) : ℕ :=
  l.getD 0 0 * l.getD 1 0 +
    Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)

/-- Replicating `OMA.S_oeis_a353075.terms` exactly. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- Replicating `OMA.S_oeis_a353075.a` exactly. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

private lemma next_eq {l : List ℕ} {c : ℕ}
    (hc : 0 < c ∧ c ∉ l ∧ 1 < Nat.gcd c (mval l))
    (hmin : ∀ k : ℕ, 0 < k → k ∉ l →
      1 < Nat.gcd k (mval l) → c ≤ k) :
    next l = c := by
  apply le_antisymm
  · exact Nat.sInf_le hc
  · exact le_csInf ⟨c, hc⟩
      (fun k hk => hmin k hk.1 hk.2.1 hk.2.2)

private lemma min_small {l : List ℕ} {c : ℕ}
    (hdec : ∀ k < c, 0 < k → k ∈ l ∨
      Nat.gcd k (mval l) ≤ 1) :
    ∀ k : ℕ, 0 < k → k ∉ l →
      1 < Nat.gcd k (mval l) → c ≤ k := by
  intro k hk0 hknot hg
  rcases Nat.lt_or_ge k c with hlt | hge
  · rcases hdec k hlt hk0 with hmem | hgcd
    · exact absurd hmem hknot
    · omega
  · exact hge

private lemma min_of_prime_factors {M c k : ℕ}
    (_hc : c.Prime)
    (hM : ∀ p : ℕ, p.Prime → p ∣ M → c ≤ p)
    (hk : 0 < k) (hg : 1 < Nat.gcd k M) : c ≤ k := by
  obtain ⟨p, hp, hpdvd⟩ :=
    Nat.exists_prime_and_dvd
      (show Nat.gcd k M ≠ 1 by omega)
  have hpM : p ∣ M :=
    dvd_trans hpdvd (Nat.gcd_dvd_right k M)
  have hpk : p ∣ k :=
    dvd_trans hpdvd (Nat.gcd_dvd_left k M)
  exact le_trans (hM p hp hpM) (Nat.le_of_dvd hk hpk)


private lemma terms_0 : terms 0 = [2, 1] := rfl

private lemma terms_1 : terms 1 = [3, 2, 1] := by
  show next (terms 0) :: terms 0 = [3, 2, 1]
  rw [terms_0, next_eq (c := 3) (by decide) (min_small (by decide))]

private lemma terms_2 : terms 2 = [7, 3, 2, 1] := by
  show next (terms 1) :: terms 1 = [7, 3, 2, 1]
  rw [terms_1, next_eq (c := 7) (by decide) (min_small (by decide))]

private lemma terms_3 : terms 3 = [5, 7, 3, 2, 1] := by
  show next (terms 2) :: terms 2 = [5, 7, 3, 2, 1]
  rw [terms_2, next_eq (c := 5) (by decide) (min_small (by decide))]

private lemma terms_4 : terms 4 = [37, 5, 7, 3, 2, 1] := by
  show next (terms 3) :: terms 3 = [37, 5, 7, 3, 2, 1]
  rw [terms_3, next_eq (c := 37) (by decide) (min_small (by decide))]

private lemma terms_5 : terms 5 = [14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 4) :: terms 4 = [14, 37, 5, 7, 3, 2, 1]
  rw [terms_4, next_eq (c := 14) (by decide) (min_small (by decide))]

private lemma terms_6 : terms 6 = [541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 5) :: terms 5 = [541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [14, 37, 5, 7, 3, 2, 1] = 541 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [14, 37, 5, 7, 3, 2, 1] = 541 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 541) _ ht0 hg
    intro p hp hpd
    have hpc : p = 541 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_5, hnext]

private lemma terms_7 : terms 7 = [8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 6) :: terms 6 = [8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [541, 14, 37, 5, 7, 3, 2, 1] = 8101 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [541, 14, 37, 5, 7, 3, 2, 1] = 8101 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 8101) _ ht0 hg
    intro p hp hpd
    have hpc : p = 8101 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_6, hnext]

private lemma terms_8 : terms 8 = [223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 7) :: terms 7 = [223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [8101, 541, 14, 37, 5, 7, 3, 2, 1] = 223 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [8101, 541, 14, 37, 5, 7, 3, 2, 1] = 4390201 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 223) _ ht0 hg
    intro p hp hpd
    have hfact : (4390201 : ℕ) = 223 * 19687 := by norm_num
    rw [hfact] at hpd
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h1 | h2
    · have hpc : p = 223 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1
      omega
    · have hpq : p = 19687 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
      omega
  rw [terms_7, hnext]

private lemma terms_9 : terms 9 = [23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 8) :: terms 8 = [23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_8, next_eq (c := 23) (by decide) (min_small (by decide))]

private lemma terms_10 : terms 10 = [73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 9) :: terms 9 = [73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_9, next_eq (c := 73) (by decide) (min_small (by decide))]

private lemma terms_11 : terms 11 = [13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 10) :: terms 10 = [13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_10, next_eq (c := 13) (by decide) (min_small (by decide))]

private lemma terms_12 : terms 12 = [1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 11) :: terms 11 = [1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 1009 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 1009 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 1009) _ ht0 hg
    intro p hp hpd
    have hpc : p = 1009 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_11, hnext]

private lemma terms_13 : terms 13 = [11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 12) :: terms 12 = [11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_12, next_eq (c := 11) (by decide) (min_small (by decide))]

private lemma terms_14 : terms 14 = [12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 13) :: terms 13 = [12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 12097 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 12097 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 12097) _ ht0 hg
    intro p hp hpd
    have hpc : p = 12097 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_13, hnext]

private lemma terms_15 : terms 15 = [46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 14) :: terms 14 = [46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_14, next_eq (c := 46) (by decide) (min_small (by decide))]

private lemma terms_16 : terms 16 = [22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 15) :: terms 15 = [22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_15, next_eq (c := 22) (by decide) (min_small (by decide))]

private lemma terms_17 : terms 17 = [4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 16) :: terms 16 = [4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_16, next_eq (c := 4) (by decide) (min_small (by decide))]

private lemma terms_18 : terms 18 = [6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 17) :: terms 17 = [6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_17, next_eq (c := 6) (by decide) (min_small (by decide))]

private lemma terms_19 : terms 19 = [8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 18) :: terms 18 = [8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_18, next_eq (c := 8) (by decide) (min_small (by decide))]

private lemma terms_20 : terms 20 = [10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 19) :: terms 19 = [10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_19, next_eq (c := 10) (by decide) (min_small (by decide))]

private lemma terms_21 : terms 21 = [12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 20) :: terms 20 = [12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_20, next_eq (c := 12) (by decide) (min_small (by decide))]

private lemma terms_22 : terms 22 = [16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 21) :: terms 21 = [16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_21, next_eq (c := 16) (by decide) (min_small (by decide))]

private lemma terms_23 : terms 23 = [18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 22) :: terms 22 = [18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_22, next_eq (c := 18) (by decide) (min_small (by decide))]

private lemma terms_24 : terms 24 = [15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 23) :: terms 23 = [15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_23, next_eq (c := 15) (by decide) (min_small (by decide))]

private lemma terms_25 : terms 25 = [9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 24) :: terms 24 = [9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_24, next_eq (c := 9) (by decide) (min_small (by decide))]

private lemma terms_26 : terms 26 = [21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 25) :: terms 25 = [21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_25, next_eq (c := 21) (by decide) (min_small (by decide))]

private lemma terms_27 : terms 27 = [24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 26) :: terms 26 = [24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_26, next_eq (c := 24) (by decide) (min_small (by decide))]

private lemma terms_28 : terms 28 = [26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 27) :: terms 27 = [26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_27, next_eq (c := 26) (by decide) (min_small (by decide))]

private lemma terms_29 : terms 29 = [20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 28) :: terms 28 = [20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_28, next_eq (c := 20) (by decide) (min_small (by decide))]

private lemma terms_30 : terms 30 = [28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 29) :: terms 29 = [28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_29, next_eq (c := 28) (by decide) (min_small (by decide))]

private lemma terms_31 : terms 31 = [30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 30) :: terms 30 = [30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_30, next_eq (c := 30) (by decide) (min_small (by decide))]

private lemma terms_32 : terms 32 = [32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 31) :: terms 31 = [32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_31, next_eq (c := 32) (by decide) (min_small (by decide))]

private lemma terms_33 : terms 33 = [34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 32) :: terms 32 = [34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_32, next_eq (c := 34) (by decide) (min_small (by decide))]

private lemma terms_34 : terms 34 = [25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 33) :: terms 33 = [25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_33, next_eq (c := 25) (by decide) (min_small (by decide))]

private lemma terms_35 : terms 35 = [859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 34) :: terms 34 = [859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 859 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 859 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 859) _ ht0 hg
    intro p hp hpd
    have hpc : p = 859 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_34, hnext]

private lemma terms_36 : terms 36 = [35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 35) :: terms 35 = [35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_35, next_eq (c := 35) (by decide) (min_small (by decide))]

private lemma terms_37 : terms 37 = [17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 36) :: terms 36 = [17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_36, next_eq (c := 17) (by decide) (min_small (by decide))]

private lemma terms_38 : terms 38 = [613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 37) :: terms 37 = [613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 613 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 613 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 613) _ ht0 hg
    intro p hp hpd
    have hpc : p = 613 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_37, hnext]

private lemma terms_39 : terms 39 = [69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 38) :: terms 38 = [69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_38, next_eq (c := 69) (by decide) (min_small (by decide))]

private lemma terms_40 : terms 40 = [42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 39) :: terms 39 = [42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 42841 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 42841 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 42841) _ ht0 hg
    intro p hp hpd
    have hpc : p = 42841 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_39, hnext]

private lemma terms_41 : terms 41 = [39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 40) :: terms 40 = [39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_40, next_eq (c := 39) (by decide) (min_small (by decide))]

private lemma terms_42 : terms 42 = [1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 41) :: terms 41 = [1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 1713601 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 1713601 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 1713601) _ ht0 hg
    intro p hp hpd
    have hpc : p = 1713601 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_41, hnext]

private lemma terms_43 : terms 43 = [19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 42) :: terms 42 = [19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_42, next_eq (c := 19) (by decide) (min_small (by decide))]

private lemma terms_44 : terms 44 = [92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 43) :: terms 43 = [92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_43, next_eq (c := 92) (by decide) (min_small (by decide))]

private lemma terms_45 : terms 45 = [27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 44) :: terms 44 = [27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_44, next_eq (c := 27) (by decide) (min_small (by decide))]

private lemma terms_46 : terms 46 = [2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 45) :: terms 45 = [2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 2549 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 2549 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 2549) _ ht0 hg
    intro p hp hpd
    have hpc : p = 2549 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_45, hnext]

private lemma terms_47 : terms 47 = [38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 46) :: terms 46 = [38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_46, next_eq (c := 38) (by decide) (min_small (by decide))]

private lemma terms_48 : terms 48 = [43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 47) :: terms 47 = [43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_47, next_eq (c := 43) (by decide) (min_small (by decide))]

private lemma terms_49 : terms 49 = [33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 48) :: terms 48 = [33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_48, next_eq (c := 33) (by decide) (min_small (by decide))]

private lemma terms_50 : terms 50 = [1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 49) :: terms 49 = [1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 1429 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 1429 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 1429) _ ht0 hg
    intro p hp hpd
    have hpc : p = 1429 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_49, hnext]

private lemma terms_51 : terms 51 = [115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 50) :: terms 50 = [115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_50, next_eq (c := 115) (by decide) (min_small (by decide))]

private lemma terms_52 : terms 52 = [44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 51) :: terms 51 = [44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_51, next_eq (c := 44) (by decide) (min_small (by decide))]

private lemma terms_53 : terms 53 = [42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 52) :: terms 52 = [42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_52, next_eq (c := 42) (by decide) (min_small (by decide))]

private lemma terms_54 : terms 54 = [36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 53) :: terms 53 = [36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_53, next_eq (c := 36) (by decide) (min_small (by decide))]

private lemma terms_55 : terms 55 = [40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 54) :: terms 54 = [40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_54, next_eq (c := 40) (by decide) (min_small (by decide))]

private lemma terms_56 : terms 56 = [48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 55) :: terms 55 = [48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_55, next_eq (c := 48) (by decide) (min_small (by decide))]

private lemma terms_57 : terms 57 = [50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 56) :: terms 56 = [50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_56, next_eq (c := 50) (by decide) (min_small (by decide))]

private lemma terms_58 : terms 58 = [52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 57) :: terms 57 = [52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_57, next_eq (c := 52) (by decide) (min_small (by decide))]

private lemma terms_59 : terms 59 = [54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 58) :: terms 58 = [54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_58, next_eq (c := 54) (by decide) (min_small (by decide))]

private lemma terms_60 : terms 60 = [45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 59) :: terms 59 = [45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_59, next_eq (c := 45) (by decide) (min_small (by decide))]

private lemma terms_61 : terms 61 = [51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 60) :: terms 60 = [51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_60, next_eq (c := 51) (by decide) (min_small (by decide))]

private lemma terms_62 : terms 62 = [57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 61) :: terms 61 = [57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_61, next_eq (c := 57) (by decide) (min_small (by decide))]

private lemma terms_63 : terms 63 = [60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 62) :: terms 62 = [60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_62, next_eq (c := 60) (by decide) (min_small (by decide))]

private lemma terms_64 : terms 64 = [49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 63) :: terms 63 = [49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_63, next_eq (c := 49) (by decide) (min_small (by decide))]

private lemma terms_65 : terms 65 = [65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 64) :: terms 64 = [65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_64, next_eq (c := 65) (by decide) (min_small (by decide))]

private lemma terms_66 : terms 66 = [55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 65) :: terms 65 = [55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_65, next_eq (c := 55) (by decide) (min_small (by decide))]

private lemma terms_67 : terms 67 = [63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 66) :: terms 66 = [63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_66, next_eq (c := 63) (by decide) (min_small (by decide))]

private lemma terms_68 : terms 68 = [138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 67) :: terms 67 = [138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_67, next_eq (c := 138) (by decide) (min_small (by decide))]

private lemma terms_69 : terms 69 = [66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 68) :: terms 68 = [66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_68, next_eq (c := 66) (by decide) (min_small (by decide))]

private lemma terms_70 : terms 70 = [56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 69) :: terms 69 = [56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_69, next_eq (c := 56) (by decide) (min_small (by decide))]

private lemma terms_71 : terms 71 = [58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 70) :: terms 70 = [58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_70, next_eq (c := 58) (by decide) (min_small (by decide))]

private lemma terms_72 : terms 72 = [62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 71) :: terms 71 = [62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_71, next_eq (c := 62) (by decide) (min_small (by decide))]

private lemma terms_73 : terms 73 = [64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 72) :: terms 72 = [64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_72, next_eq (c := 64) (by decide) (min_small (by decide))]

private lemma terms_74 : terms 74 = [68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 73) :: terms 73 = [68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_73, next_eq (c := 68) (by decide) (min_small (by decide))]

private lemma terms_75 : terms 75 = [70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 74) :: terms 74 = [70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_74, next_eq (c := 70) (by decide) (min_small (by decide))]

private lemma terms_76 : terms 76 = [72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 75) :: terms 75 = [72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_75, next_eq (c := 72) (by decide) (min_small (by decide))]

private lemma terms_77 : terms 77 = [74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 76) :: terms 76 = [74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_76, next_eq (c := 74) (by decide) (min_small (by decide))]

private lemma terms_78 : terms 78 = [41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 77) :: terms 77 = [41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_77, next_eq (c := 41) (by decide) (min_small (by decide))]

private lemma terms_79 : terms 79 = [3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 78) :: terms 78 = [3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 3067 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 3067 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 3067) _ ht0 hg
    intro p hp hpd
    have hpc : p = 3067 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_78, hnext]

private lemma terms_80 : terms 80 = [131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 79) :: terms 79 = [131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_79, next_eq (c := 131) (by decide) (min_small (by decide))]

private lemma terms_81 : terms 81 = [404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 80) :: terms 80 = [404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 404713 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 404713 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 404713) _ ht0 hg
    intro p hp hpd
    have hpc : p = 404713 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_80, hnext]

private lemma terms_82 : terms 82 = [75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 81) :: terms 81 = [75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_81, next_eq (c := 75) (by decide) (min_small (by decide))]

private lemma terms_83 : terms 83 = [107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 82) :: terms 82 = [107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_82, next_eq (c := 107) (by decide) (min_small (by decide))]

private lemma terms_84 : terms 84 = [77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 83) :: terms 83 = [77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_83, next_eq (c := 77) (by decide) (min_small (by decide))]

private lemma terms_85 : terms 85 = [8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 84) :: terms 84 = [8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 8269 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 8269 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 8269) _ ht0 hg
    intro p hp hpd
    have hpc : p = 8269 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_84, hnext]

private lemma terms_86 : terms 86 = [80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 85) :: terms 85 = [80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_85, next_eq (c := 80) (by decide) (min_small (by decide))]

private lemma terms_87 : terms 87 = [59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 86) :: terms 86 = [59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_86, next_eq (c := 59) (by decide) (min_small (by decide))]

private lemma terms_88 : terms 88 = [88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 87) :: terms 87 = [88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_87, next_eq (c := 88) (by decide) (min_small (by decide))]

private lemma terms_89 : terms 89 = [161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 88) :: terms 88 = [161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_88, next_eq (c := 161) (by decide) (min_small (by decide))]

private lemma terms_90 : terms 90 = [47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 89) :: terms 89 = [47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_89, next_eq (c := 47) (by decide) (min_small (by decide))]

private lemma terms_91 : terms 91 = [7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 90) :: terms 90 = [7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 7681 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 7681 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 7681) _ ht0 hg
    intro p hp hpd
    have hpc : p = 7681 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_90, hnext]

private lemma terms_92 : terms 92 = [78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 91) :: terms 91 = [78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_91, next_eq (c := 78) (by decide) (min_small (by decide))]

private lemma terms_93 : terms 93 = [606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 92) :: terms 92 = [606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 606721 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 606721 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 606721) _ ht0 hg
    intro p hp hpd
    have hpc : p = 606721 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_92, hnext]

private lemma terms_94 : terms 94 = [29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 93) :: terms 93 = [29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_93, next_eq (c := 29) (by decide) (min_small (by decide))]

private lemma terms_95 : terms 95 = [76, 29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 94) :: terms 94 = [76, 29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  rw [terms_94, next_eq (c := 76) (by decide) (min_small (by decide))]

private lemma terms_96 : terms 96 = [2251, 76, 29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] := by
  show next (terms 95) :: terms 95 = [2251, 76, 29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1]
  have hnext : next [76, 29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 2251 := by
    apply next_eq (by decide)
    intro t ht0 _ hg
    have hM : mval [76, 29, 606721, 78, 7681, 47, 161, 88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74, 72, 70, 68, 64, 62, 58, 56, 66, 138, 63, 55, 65, 49, 60, 57, 51, 45, 54, 52, 50, 48, 40, 36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34, 32, 30, 28, 20, 26, 24, 21, 9, 15, 18, 16, 12, 10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] = 2251 := by decide
    rw [hM] at hg
    apply min_of_prime_factors (by norm_num : Nat.Prime 2251) _ ht0 hg
    intro p hp hpd
    have hpc : p = 2251 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
    omega
  rw [terms_95, hnext]

private lemma h1 : ∀ m : ℕ, 1 ≤ m → m ≤ 30 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm1 hm30
  interval_cases m
  · exact ⟨1, by norm_num, by rw [a, terms_1]; decide⟩
  · exact ⟨2, by norm_num, by rw [a, terms_2]; decide⟩
  · exact ⟨3, by norm_num, by rw [a, terms_3]; decide⟩
  · exact ⟨19, by norm_num, by rw [a, terms_19]; decide⟩
  · exact ⟨5, by norm_num, by rw [a, terms_5]; decide⟩
  · exact ⟨20, by norm_num, by rw [a, terms_20]; decide⟩
  · exact ⟨4, by norm_num, by rw [a, terms_4]; decide⟩
  · exact ⟨21, by norm_num, by rw [a, terms_21]; decide⟩
  · exact ⟨27, by norm_num, by rw [a, terms_27]; decide⟩
  · exact ⟨22, by norm_num, by rw [a, terms_22]; decide⟩
  · exact ⟨15, by norm_num, by rw [a, terms_15]; decide⟩
  · exact ⟨23, by norm_num, by rw [a, terms_23]; decide⟩
  · exact ⟨13, by norm_num, by rw [a, terms_13]; decide⟩
  · exact ⟨7, by norm_num, by rw [a, terms_7]; decide⟩
  · exact ⟨26, by norm_num, by rw [a, terms_26]; decide⟩
  · exact ⟨24, by norm_num, by rw [a, terms_24]; decide⟩
  · exact ⟨39, by norm_num, by rw [a, terms_39]; decide⟩
  · exact ⟨25, by norm_num, by rw [a, terms_25]; decide⟩
  · exact ⟨45, by norm_num, by rw [a, terms_45]; decide⟩
  · exact ⟨31, by norm_num, by rw [a, terms_31]; decide⟩
  · exact ⟨28, by norm_num, by rw [a, terms_28]; decide⟩
  · exact ⟨18, by norm_num, by rw [a, terms_18]; decide⟩
  · exact ⟨11, by norm_num, by rw [a, terms_11]; decide⟩
  · exact ⟨29, by norm_num, by rw [a, terms_29]; decide⟩
  · exact ⟨36, by norm_num, by rw [a, terms_36]; decide⟩
  · exact ⟨30, by norm_num, by rw [a, terms_30]; decide⟩
  · exact ⟨47, by norm_num, by rw [a, terms_47]; decide⟩
  · exact ⟨32, by norm_num, by rw [a, terms_32]; decide⟩
  · exact ⟨96, by norm_num, by rw [a, terms_96]; decide⟩
  · exact ⟨33, by norm_num, by rw [a, terms_33]; decide⟩

theorem main : ∀ m : ℕ, 1 ≤ m → m ≤ 30 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m :=
  h1

end Musemath.OeisA353075
