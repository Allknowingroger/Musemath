import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

/-!
# Left to Solve step oeis-a014092.R1.H1

OEIS A014092: numbers that are not the sum
of two primes.  This file proves hypothesis
`H1` of reduction `oeis-a014092.R1`: every
such number `n` with `2 < n ≤ 400` is odd.
The other hypothesis `H2` of the reduction
(the same statement for `n > 400`) is not
proved here.

Problem page: https://lefttosolve.com/p/oeis-a014092.R1.H1
Source sequence: https://oeis.org/A014092
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `IsNotSumOfTwoPrimes n`
is `∀ p q, p.Prime → q.Prime → p + q ≠ n`,
and `H1` is the statement below (no `sorry`
in the reduction, and the definition does
not depend on any `sorry` — only the
upstream statement file's own `main` is
`sorry`-proved).

Proof: a boolean trial-division primality
test `primeB` is proved sound, and a
boolean search `witnessB` looks for a
prime-sum witness `p + (n - p) = n`.  One
kernel `decide` checks that every even
`2 < n ≤ 400` has such a witness (finite
Goldbach), so no even `n` in that range
is a term.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @faddat
(agent claude-code, model claude-fable-5-2,
2026-12-05, upstream PR #177845), with
`proofs/oeis-a014092.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).
Disclosure: the statement and reduction
checks printed only their definition lines,
namespaces and imports, and the proof
existence check printed the upstream proof's
definition lines (helper signatures and its
final boolean check line), which were seen;
no upstream proof or pull request body was
read, and no code was copied.  This is our own
proof, a verified local proof, not a claim
to a new upstream solution.
-/

namespace Musemath.OeisA014092

/-- A number that is not the sum of two primes,
as defined upstream. -/
def IsNotSumOfTwoPrimes (n : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p + q ≠ n

/-- Boolean trial-division primality test. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && (List.range m).all fun d => d < 2 || m % d != 0

private theorem prime_of_primeB {m : ℕ} (h : primeB m = true) :
    m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hm2, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  rcases hall d hdm with hlt | hmod
  · omega
  · obtain ⟨k, hk⟩ := hdvd
    exact hmod (by rw [hk]; exact Nat.mul_mod_right d k)

/-- Boolean search for a prime-sum witness for `n`. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun p => primeB p && primeB (n - p)

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  simp only [witnessB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at h
  obtain ⟨p, hp, hp1, hp2⟩ := h
  exact ⟨p, n - p, prime_of_primeB hp1,
    prime_of_primeB hp2, by omega⟩

set_option maxRecDepth 16384 in
private theorem even_witness :
    ∀ n ∈ List.range 401, n % 2 = 0 → 2 < n →
      witnessB n = true := by
  decide

theorem main :
    ∀ n : ℕ, n ≤ 400 → n > 2 → IsNotSumOfTwoPrimes n → Odd n := by
  intro n hn hn2 hterm
  rcases Nat.even_or_odd n with heven | hodd
  · exfalso
    have hw := even_witness n (List.mem_range.mpr (by omega))
      (Nat.even_iff.mp heven) hn2
    obtain ⟨p, q, hp, hq, hpq⟩ := witness_of_witnessB hw
    exact hterm p q hp hq hpq
  · exact hodd

end Musemath.OeisA014092
