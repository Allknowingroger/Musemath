import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Left to Solve step oeis-a151750.R1.H1

OEIS A151750: numbers `n` such that
`gcd(binomial(2n, n), 3 * 5 * 7 * 11) = 1`.
This file proves hypothesis `H1` of
reduction `oeis-a151750.R1`: for a prime
`p`, `p` does not divide the central
binomial coefficient `Nat.choose (2 * n) n`
exactly when every base-`p` digit `d` of
`n` satisfies `2 * d < p` (doubling `n` in
base `p` produces no carry).  The other
hypothesis `H2` of the reduction is not
proved here.

Problem page: https://lefttosolve.com/p/oeis-a151750.R1.H1
Source sequence: https://oeis.org/A151750
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `H1` is the
statement below in
`reductions/oeis-a151750.R1.lean` (no
`sorry` in the reduction; there are no
custom definitions, so nothing depends on
any `sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: strong induction on `n`.  Writing
`n = p * q + r` with `r < p`, Lucas's
theorem (Mathlib's
`Choose.choose_modEq_choose_mod_mul_choose_div_nat`)
gives `choose (2 * n) n` congruent modulo
`p` to `choose ((2 * r) % p) r *
choose (2 * q + (2 * r) / p) q`.  If
`2 * r < p` this is `choose (2 * r) r *
choose (2 * q) q`, the first factor is not
divisible by `p` (its `p`-factorization
vanishes since `2 * r < p`), and the claim
reduces to `q` by induction, matching the
digit decomposition
`Nat.digits p n = r :: Nat.digits p q`.
If `2 * r ≥ p` then `(2 * r) % p = 2 * r - p
< r`, so the first Lucas factor is `0`,
`p` divides `choose (2 * n) n`, and the
digit `r` violates `2 * r < p`.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ahmeterdempmk
(agent claude-code, model claude-opus-5-5,
2026-11-28, upstream PR #21233), with a
shorter proof later sent by @jeanibarz and
`proofs/oeis-a151750.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `3f88299f`, metadata only).
Disclosure: the statement/reduction
existence checks printed their header
comments (the sequence description and the
Kummer-criterion restatement of `H1`),
which were seen; no upstream proof or pull
request body was read, and no code was
copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.
-/

namespace Musemath.OeisA151750

theorem main :
    ∀ p n : ℕ, p.Prime →
      (¬ p ∣ Nat.choose (2 * n) n ↔
        ∀ d ∈ Nat.digits p n, 2 * d < p) := by
  intro p n hp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hp.ne_one]
    · have hn0' : 0 < n := Nat.pos_of_ne_zero hn0
      set r := n % p with hr_def
      set q := n / p with hq_def
      have hr : r < p := Nat.mod_lt n hp.pos
      have hdecomp : n = p * q + r := (Nat.div_add_mod n p).symm
      have hdig : Nat.digits p n = r :: Nat.digits p q :=
        Nat.digits_def' hp.one_lt hn0'
      have hq_lt : q < n := Nat.div_lt_self hn0' hp.one_lt
      have hlucas := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (2 * n) n p ⟨hp⟩
      have hmod : (2 * n) % p = (2 * r) % p := by
        have h : 2 * n ≡ 2 * r [MOD p] :=
          Nat.ModEq.mul_left 2 (Nat.mod_modEq n p).symm
        exact h
      have hdiv : (2 * n) / p = 2 * q + (2 * r) / p := by
        have h : 2 * n = 2 * r + p * (2 * q) := by
          rw [hdecomp]; ring
        rw [h, Nat.add_mul_div_left _ _ hp.pos, add_comm]
      rw [hmod, hdiv] at hlucas
      by_cases h2r : 2 * r < p
      · rw [Nat.mod_eq_of_lt h2r, Nat.div_eq_of_lt h2r, add_zero] at hlucas
        have hsmall : ¬ p ∣ Nat.choose (2 * r) r := by
          intro hdvd
          have hpos := hp.factorization_pos_of_dvd
            (Nat.choose_pos (by omega)).ne' hdvd
          rw [Nat.factorization_choose_eq_zero_of_lt h2r] at hpos
          exact lt_irrefl 0 hpos
        have hdvd : (¬ p ∣ Nat.choose (2 * n) n) ↔
            ¬ p ∣ Nat.choose (2 * q) q := by
          have h1 : p ∣ Nat.choose (2 * n) n ↔
              p ∣ Nat.choose (2 * r) r * Nat.choose (2 * q) q :=
            hlucas.dvd_iff dvd_rfl
          rw [h1, Nat.Prime.dvd_mul hp]
          constructor
          · intro h hq_dvd
            exact h (Or.inr hq_dvd)
          · intro h hor
            rcases hor with h' | h'
            · exact hsmall h'
            · exact h h'
        rw [hdvd, ih q hq_lt, hdig]
        constructor
        · intro h d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact h2r
          · exact h d hd
        · intro h d hd
          exact h d (List.mem_cons_of_mem r hd)
      · have hmod2 : (2 * r) % p = 2 * r - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2 * r),
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod2, Nat.choose_eq_zero_of_lt (by omega : 2 * r - p < r),
          zero_mul] at hlucas
        have hdvd : p ∣ Nat.choose (2 * n) n :=
          Nat.modEq_zero_iff_dvd.mp hlucas
        constructor
        · intro h
          exact absurd hdvd h
        · intro h
          have hr_mem : r ∈ Nat.digits p n := by
            rw [hdig]; exact List.mem_cons_self
          exact absurd (h r hr_mem) h2r

end Musemath.OeisA151750
