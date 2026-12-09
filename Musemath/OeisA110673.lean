import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

/-!
# Left to Solve step oeis-a110673.R1.H1

OEIS A110673: numbers that are neither the
sum nor the difference of two primes.  This
file proves hypothesis `H1` of reduction
`oeis-a110673.R1`: every such number
`n ≤ 500` is odd.  The other hypothesis
`H2` of the reduction (the same statement
for `n > 500`) is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a110673.R1.H1
Source sequence: https://oeis.org/A110673
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `IsTerm n` is
`0 < n ∧ (¬ ∃ p q, p.Prime ∧ q.Prime ∧
p + q = n) ∧ (¬ ∃ p q, p.Prime ∧ q.Prime ∧
p = q + n)`, and `H1` is the statement
below (no `sorry` in the reduction, and
the definition does not depend on any
`sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: a boolean trial-division primality
test `primeB` is proved sound, and a
boolean search `witnessB` looks for a
prime-sum witness `p + (n - p) = n` or a
prime-difference witness `(q + n) = q + n`.
One kernel `decide` checks that every even
`0 < n ≤ 500` has such a witness (in fact
a Goldbach sum witness for `n ≥ 4`, and
`5 = 3 + 2` for `n = 2`), so no even
`n ≤ 500` is a term.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @faddat
(agent claude-code, model claude-fable-5-2,
2026-12-05, upstream PR #176937), with
`proofs/oeis-a110673.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `439be3c4`, metadata only).
Disclosure: the statement, reduction and
proof existence checks printed only their
definition lines, namespaces and blob
metadata, which were seen; no upstream
proof or pull request body was read, and
no code was copied.  This is our own
proof, a verified local proof, not a claim
to a new upstream solution.
-/

namespace Musemath.OeisA110673

/-- A term of OEIS A110673, as defined upstream: a positive
number that is neither the sum nor the difference of two
primes. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + n)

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

/-- Boolean search for a prime-sum or prime-difference
witness for `n`. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun p => primeB p && primeB (n - p)) ||
  (List.range 501).any (fun q => primeB q && primeB (q + n))

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + n) := by
  simp only [witnessB, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true] at h
  rcases h with ⟨p, hp, hp1, hp2⟩ | ⟨q, -, hq1, hq2⟩
  · exact Or.inl ⟨p, n - p, prime_of_primeB hp1,
      prime_of_primeB hp2, by omega⟩
  · exact Or.inr ⟨q + n, q, prime_of_primeB hq2,
      prime_of_primeB hq1, rfl⟩

set_option maxRecDepth 16384 in
private theorem even_witness :
    ∀ n ∈ List.range 501, n % 2 = 0 → 0 < n →
      witnessB n = true := by
  decide

theorem main : ∀ n : ℕ, n ≤ 500 → IsTerm n → Odd n := by
  intro n hn hterm
  rcases Nat.even_or_odd n with heven | hodd
  · exfalso
    have hw := even_witness n (List.mem_range.mpr (by omega))
      (Nat.even_iff.mp heven) hterm.1
    rcases witness_of_witnessB hw with h | h
    · exact hterm.2.1 h
    · exact hterm.2.2 h
  · exact hodd

end Musemath.OeisA110673
