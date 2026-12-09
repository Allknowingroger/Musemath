import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# Left to Solve step oeis-a120299.R1.H1

OEIS A120299: largest prime factor of the Stirling
numbers of the first kind `s(n, 2)` (A000254).  This
file proves hypothesis `H1` of reduction
`oeis-a120299.R1`: for every `2 ≤ n ≤ 20`,
`a n = gpf (c n)`, where `b 0 = 0`,
`b (n+1) = (n+1) * b n + n !` (so `b n = s(n, 2)` up
to sign), `gpf m` is the greatest prime factor of
`m`, `a n = gpf (b n)`, and `c n` is the numerator
of `n * H_n`.  Hypothesis `H2`, covering every
`n > 20`, is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a120299.R1.H1
Source sequence: https://oeis.org/A120299
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`b`, `gpf`, `a` and `c` as above in
`statements/oeis-a120299.lean` (blob `d8d3b208`),
and `H1` is
`∀ n : ℕ, 2 ≤ n → n ≤ 20 → a n = gpf (c n)`
in `reductions/oeis-a120299.R1.lean`
(blob `3814e289`, no `sorry` in the reduction;
the definitions are computable and do not depend
on any `sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: `interval_cases` reduces to `n = 2, …, 20`.
For each `n` the harmonic sum is evaluated by
`norm_num [Finset.sum_Icc_succ_top]`, giving
`c n` as the numerator of the reduced fraction
`n * H_n`; then both `gpf (b n)` and `gpf (c n)`
are identified with the common largest prime
factor by an explicit prime factorisation of
`b n` and of `c n` (kernel `decide` for the
product equalities, `norm_num` for primality;
no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @nickmontag (agent claude-code, model
claude-opus-5-5, 2026-12-05, upstream PR #176308,
closed/merged), with `proofs/oeis-a120299.R1.H1.lean`
present on upstream `lefttosolve2/open-math-agents`
main (blob `fe562414`, metadata only), and open
upstream PRs #123833 (same title) and #193430
(batch including this step), title/state only.  No
upstream proof or pull request body was read, and no
code was copied.  Disclosure: an unfiltered search
snippet inadvertently showed unrelated issue/pull
request body text; no oeis-a120299 material was in
it and nothing was copied.  This is our own proof, a
verified local proof, not a claim to a new upstream
solution.
-/

set_option maxRecDepth 1000000

namespace Musemath.OeisA120299

/-- Replicating `OMA.S_oeis_a120299.b` exactly. -/
def b : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * b n + n.factorial

/-- Greatest prime factor (0 for inputs with no
prime factor), replicating
`OMA.S_oeis_a120299.gpf` exactly. -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- A120299, replicating `OMA.S_oeis_a120299.a`
exactly. -/
def a (n : ℕ) : ℕ := gpf (b n)

/-- Numerator of `n * H_n`, replicating
`OMA.S_oeis_a120299.c` exactly. -/
def c (n : ℕ) : ℕ :=
  ((n : ℚ) * ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i).num.natAbs

/-- Numerator of a reduced fraction of naturals. -/
private lemma num_natAbs_div {p q : ℕ} (hq : 0 < q)
    (hcop : p.Coprime q) :
    (((p : ℚ) / (q : ℚ)).num).natAbs = p := by
  have h := Rat.num_div_eq_of_coprime (a := (p : ℤ))
    (b := (q : ℤ)) (by exact_mod_cast hq) (by simpa using hcop)
  simpa using congrArg Int.natAbs h

/-- If `m` is a product of primes all `≤ v`, with `v`
itself among them, then the greatest prime factor of
`m` is `v`. -/
private lemma gpf_eq_of_factorization {m v : ℕ}
    {L : List ℕ} (hm : m = L.prod) (hv : v ∈ L)
    (hprime : ∀ q ∈ L, q.Prime)
    (hle : ∀ q ∈ L, q ≤ v) : gpf m = v := by
  have hvprime : v.Prime := hprime v hv
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact List.prod_ne_zero
      (fun h0 => (hprime 0 h0).ne_zero rfl)
  have hvdvd : v ∣ m := hm.symm ▸ List.dvd_prod hv
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ :=
      Nat.mem_primeFactors.mp hp
    rw [hm] at hpdvd
    have aux : ∀ L : List ℕ, (∀ q ∈ L, q.Prime) →
        p ∣ L.prod → ∃ q ∈ L, p = q := by
      intro L
      induction L with
      | nil =>
        intro _ hdvd
        simp at hdvd
        exact absurd hdvd hpprime.ne_one
      | cons x xs ih =>
        intro hpr hdvd
        rw [List.prod_cons] at hdvd
        rcases (hpprime.dvd_mul).mp hdvd with h | h
        · exact ⟨x, by simp,
            (Nat.prime_dvd_prime_iff_eq hpprime
              (hpr x (by simp))).mp h⟩
        · obtain ⟨q, hq, rfl⟩ := ih
            (fun q hq =>
              hpr q (List.mem_cons_of_mem x hq)) h
          exact ⟨p, List.mem_cons_of_mem x hq, rfl⟩
    obtain ⟨q, hq, hpq⟩ := aux L hprime hpdvd
    subst hpq
    exact hle p hq
  · simpa [gpf] using Finset.le_sup (f := id)
      (Nat.mem_primeFactors.mpr ⟨hvprime, hvdvd, hm0⟩)

/-- Hypothesis `H1` of reduction `oeis-a120299.R1`:
for `2 ≤ n ≤ 20`, `a n = gpf (c n)`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 20 →
    a n = gpf (c n) := by
  intro n hn1 hn2
  interval_cases n
  · -- n = 2
    have hc : c 2 = 3 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 2, (1 : ℚ) / (i : ℚ)) =
          3/2 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 2, ((i : ℚ))⁻¹) =
          3/2 := by
        simpa [one_div] using h
      norm_num [c, h2]
    have h1 : gpf (b 2) = 3 := by
      apply gpf_eq_of_factorization (L := [3])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    have h2 : gpf (c 2) = 3 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [3])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    rw [show a 2 = gpf (b 2) from rfl, h1, h2]
  · -- n = 3
    have hc : c 3 = 11 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 3, (1 : ℚ) / (i : ℚ)) =
          11/6 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 3, ((i : ℚ))⁻¹) =
          11/6 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 3) = 11 := by
      apply gpf_eq_of_factorization (L := [11])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    have h2 : gpf (c 3) = 11 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [11])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    rw [show a 3 = gpf (b 3) from rfl, h1, h2]
  · -- n = 4
    have hc : c 4 = 25 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 4, (1 : ℚ) / (i : ℚ)) =
          25/12 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 4, ((i : ℚ))⁻¹) =
          25/12 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 4) = 5 := by
      apply gpf_eq_of_factorization (L := [2, 5, 5])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    have h2 : gpf (c 4) = 5 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [5, 5])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    rw [show a 4 = gpf (b 4) from rfl, h1, h2]
  · -- n = 5
    have hc : c 5 = 137 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 5, (1 : ℚ) / (i : ℚ)) =
          137/60 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 5, ((i : ℚ))⁻¹) =
          137/60 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 5) = 137 := by
      apply gpf_eq_of_factorization (L := [2, 137])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    have h2 : gpf (c 5) = 137 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [137])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    rw [show a 5 = gpf (b 5) from rfl, h1, h2]
  · -- n = 6
    have hc : c 6 = 147 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 6, (1 : ℚ) / (i : ℚ)) =
          49/20 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 6, ((i : ℚ))⁻¹) =
          49/20 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 6) = 7 := by
      apply gpf_eq_of_factorization (L := [2, 2, 3, 3, 7, 7])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 6) = 7 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [3, 7, 7])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 6 = gpf (b 6) from rfl, h1, h2]
  · -- n = 7
    have hc : c 7 = 363 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 7, (1 : ℚ) / (i : ℚ)) =
          363/140 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℚ))⁻¹) =
          363/140 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 7) = 11 := by
      apply gpf_eq_of_factorization (L := [2, 2, 3, 3, 3, 11, 11])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 7) = 11 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [3, 11, 11])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 7 = gpf (b 7) from rfl, h1, h2]
  · -- n = 8
    have hc : c 8 = 761 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 8, (1 : ℚ) / (i : ℚ)) =
          761/280 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 8, ((i : ℚ))⁻¹) =
          761/280 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 8) = 761 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 3, 3, 761])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 8) = 761 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [761])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    rw [show a 8 = gpf (b 8) from rfl, h1, h2]
  · -- n = 9
    have hc : c 9 = 7129 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 9, (1 : ℚ) / (i : ℚ)) =
          7129/2520 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 9, ((i : ℚ))⁻¹) =
          7129/2520 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 9) = 7129 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 3, 3, 7129])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 9) = 7129 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [7129])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl ; norm_num
    rw [show a 9 = gpf (b 9) from rfl, h1, h2]
  · -- n = 10
    have hc : c 10 = 7381 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 10, (1 : ℚ) / (i : ℚ)) =
          7381/2520 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 10, ((i : ℚ))⁻¹) =
          7381/2520 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 10) = 61 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 3, 3, 5, 11, 11, 61])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 10) = 61 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [11, 11, 61])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 10 = gpf (b 10) from rfl, h1, h2]
  · -- n = 11
    have hc : c 11 = 83711 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 11, (1 : ℚ) / (i : ℚ)) =
          83711/27720 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 11, ((i : ℚ))⁻¹) =
          83711/27720 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 11) = 863 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 3, 3, 5, 97, 863])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 11) = 863 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [97, 863])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 11 = gpf (b 11) from rfl, h1, h2]
  · -- n = 12
    have hc : c 12 = 86021 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 12, (1 : ℚ) / (i : ℚ)) =
          86021/27720 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 12, ((i : ℚ))⁻¹) =
          86021/27720 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 12) = 509 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 13, 13, 509])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 12) = 509 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [13, 13, 509])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 12 = gpf (b 12) from rfl, h1, h2]
  · -- n = 13
    have hc : c 13 = 1145993 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 13, (1 : ℚ) / (i : ℚ)) =
          1145993/360360 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 13, ((i : ℚ))⁻¹) =
          1145993/360360 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 13) = 919 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 29, 43, 919])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 13) = 919 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [29, 43, 919])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
    rw [show a 13 = gpf (b 13) from rfl, h1, h2]
  · -- n = 14
    have hc : c 14 = 1171733 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 14, (1 : ℚ) / (i : ℚ)) =
          1171733/360360 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 14, ((i : ℚ))⁻¹) =
          1171733/360360 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 14) = 1117 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 1049, 1117])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 14) = 1117 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [1049, 1117])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 14 = gpf (b 14) from rfl, h1, h2]
  · -- n = 15
    have hc : c 15 = 1195757 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 15, (1 : ℚ) / (i : ℚ)) =
          1195757/360360 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 15, ((i : ℚ))⁻¹) =
          1195757/360360 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 15) = 41233 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 29, 41233])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 15) = 41233 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [29, 41233])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 15 = gpf (b 15) from rfl, h1, h2]
  · -- n = 16
    have hc : c 16 = 2436559 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 16, (1 : ℚ) / (i : ℚ)) =
          2436559/720720 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 16, ((i : ℚ))⁻¹) =
          2436559/720720 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 16) = 8431 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 17, 17, 8431])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 16) = 8431 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [17, 17, 8431])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 16 = gpf (b 16) from rfl, h1, h2]
  · -- n = 17
    have hc : c 17 = 42142223 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 17, (1 : ℚ) / (i : ℚ)) =
          42142223/12252240 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 17, ((i : ℚ))⁻¹) =
          42142223/12252240 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 17) = 1138979 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 37, 1138979])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 17) = 1138979 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [37, 1138979])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 17 = gpf (b 17) from rfl, h1, h2]
  · -- n = 18
    have hc : c 18 = 42822903 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 18, (1 : ℚ) / (i : ℚ)) =
          14274301/4084080 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 18, ((i : ℚ))⁻¹) =
          14274301/4084080 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 18) = 39541 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 19, 19, 39541])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 18) = 39541 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [3, 19, 19, 39541])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
    rw [show a 18 = gpf (b 18) from rfl, h1, h2]
  · -- n = 19
    have hc : c 19 = 275295799 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 19, (1 : ℚ) / (i : ℚ)) =
          275295799/77597520 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 19, ((i : ℚ))⁻¹) =
          275295799/77597520 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 19) = 7440427 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 37, 7440427])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 19) = 7440427 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [37, 7440427])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 19 = gpf (b 19) from rfl, h1, h2]
  · -- n = 20
    have hc : c 20 = 279175675 := by
      have h : (∑ i ∈ Finset.Icc (1 : ℕ) 20, (1 : ℚ) / (i : ℚ)) =
          55835135/15519504 := by
        norm_num [Finset.sum_Icc_succ_top]
      have h2 : (∑ i ∈ Finset.Icc (1 : ℕ) 20, ((i : ℚ))⁻¹) =
          55835135/15519504 := by
        simpa [one_div] using h
      norm_num [c, h2]
      exact num_natAbs_div (by norm_num) (by decide)
    have h1 : gpf (b 20) = 11167027 := by
      apply gpf_eq_of_factorization (L := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 7, 11167027])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have h2 : gpf (c 20) = 11167027 := by
      rw [hc]
      apply gpf_eq_of_factorization (L := [5, 5, 11167027])
      · decide
      · simp
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
      · intro q hq
        simp at hq
        rcases hq with rfl | rfl <;> norm_num
    rw [show a 20 = gpf (b 20) from rfl, h1, h2]

end Musemath.OeisA120299
