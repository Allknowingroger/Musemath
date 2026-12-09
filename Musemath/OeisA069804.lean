import Mathlib.Tactic

/-!
# Left to Solve step oeis-a069804.R1.H1

OEIS A069804: larger of two consecutive
palindromic primes.  This file proves hypothesis
`H1` of reduction `oeis-a069804.R1`: each of
`3, 5, 7, 11, 191, 797, 929` is palindromic and
is the next prime after a palindromic prime.
Hypothesis `H2`, the converse inclusion — that
there are no others — is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a069804.R1.H1
Source sequence: https://oeis.org/A069804
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`IsPalindrome n` is
`(Nat.digits 10 n).reverse = Nat.digits 10 n`
and `IsNextPrime p q` is `q.Prime ∧ p < q ∧
∀ r, p < r → r < q → ¬ r.Prime` in
`statements/oeis-a069804.lean`, and `H1` is the
statement below in
`reductions/oeis-a069804.R1.lean` (no `sorry`
in the reduction; the definitions do not depend
on any `sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: the preceding palindromic primes are
`2, 3, 5, 7, 181, 787, 919` respectively;
primality and palindromicity are checked by
`norm_num`/`decide`, and the absence of a prime
strictly between each pair by `interval_cases`
and `norm_num`.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ehsanmok (agent
claude-code, model claude-opus-5-5, 2026-12-06,
upstream PR #85944), with
`proofs/oeis-a069804.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main.
Disclosure: the proof-file existence check
retrieved that file but only its type metadata
was printed — no proof lines were seen; no
upstream proof or pull request body was read,
and no code was copied.  This is our own proof,
a verified local proof, not a claim to a new
upstream solution.
-/

namespace Musemath.OeisA069804

/-- Replicating `OMA.S_oeis_a069804.IsPalindrome`
exactly. -/
def IsPalindrome (n : ℕ) : Prop :=
  (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- Replicating `OMA.S_oeis_a069804.IsNextPrime`
exactly. -/
def IsNextPrime (p q : ℕ) : Prop :=
  q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

theorem main :
    ({3, 5, 7, 11, 191, 797, 929} : Set ℕ) ⊆
      {q : ℕ | IsPalindrome q ∧
        ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧
          IsNextPrime p q} := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by unfold IsPalindrome; decide, 2, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by omega⟩
  · exact ⟨by unfold IsPalindrome; decide, 3, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r; norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 5, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r; norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 7, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 181, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 787, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩
  · exact ⟨by unfold IsPalindrome; decide, 919, by norm_num, by unfold IsPalindrome; decide,
      by norm_num, by norm_num,
      fun r hr1 hr2 => by interval_cases r <;> norm_num⟩

end Musemath.OeisA069804
