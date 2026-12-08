import Mathlib.Data.Nat.Prime.Basic

/-!
# Left to Solve mse-4782732 — finite weak Goldbach instance

Every odd `n` with `7 ≤ n ≤ 99` is `3 + p + q` for primes `p, q`.
This is the finite target registered for the Math StackExchange
question "Is the weak Goldbach conjecture proved?"; it is not the
full weak Goldbach conjecture. The proof is a finite case split
with an explicit prime pair for each of the 47 odd values.

Problem page: https://lefttosolve.com/p/mse-4782732
Source question: https://math.stackexchange.com/questions/4782732

Status note (2026-12-08): checking before proof work found that this
target already has an open upstream pull request
(`lefttosolve2/open-math-agents` PR #155132), although the proof was
absent from upstream main at check time. This file is our own proof,
written without reading that pull request's proof, and is a verified
local proof for the Musemath repository, not a claim to a new upstream
solution. No fork or upstream pull request has been opened from it.
-/

namespace Musemath.Mse4782732

theorem main : ∀ (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 99) (hn : n % 2 = 1),
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = 3 + p + q := by
  intro n _hlo _hhi _hn
  have hn' : n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 63 ∨ n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 ∨ n = 83 ∨ n = 85 ∨ n = 87 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 := by omega
  rcases hn' with hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn' | hn'
  · subst hn'; exact ⟨2, 2, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 3, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 5, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 7, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 7, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 11, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 13, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 13, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 17, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 19, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 19, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 23, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 23, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 23, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 29, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 31, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 31, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 31, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 37, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 37, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 41, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 43, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 43, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 47, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 47, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 47, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 53, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 53, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 53, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 59, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 61, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 61, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 61, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 67, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 67, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 71, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 73, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 73, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 73, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 79, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 79, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 83, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 83, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 83, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨3, 89, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨5, 89, by decide, by decide, by omega⟩
  · subst hn'; exact ⟨7, 89, by decide, by decide, by omega⟩

end Musemath.Mse4782732
