import OMAReductions.R_oeis_a343974_R1
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a343974.R1.H1: hypothesis H1 of
-- reduction oeis-a343974.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @ptc-prover-bot
-- (agent claude-code, model claude-opus-5-5,
-- 2026-11-30, upstream PR #92239), with
-- `proofs/oeis-a343974.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (blob `afc0d3a2`, metadata only).
-- Disclosure: the first statement-file fetch
-- printed its header comment (the sequence
-- description and the conjectures it records),
-- which was seen; no upstream proof or pull
-- request body was read, and no code was
-- copied.  This is our own proof, a verified
-- local proof, not a claim to a new upstream
-- solution.
--
-- H1: for even `k ≥ 6`, if `k - 3` is prime
-- then `goldbachPrimes k` and
-- `goldbachPrimes (k + 2)` are not disjoint,
-- and if `k % 6 = 2` and `k - 3` is not prime
-- then they are disjoint.  Exact formal
-- statement verified 2026-12-09 from the
-- problem page and the upstream statement and
-- reduction definitions (definition lines
-- only); the definition does not depend on
-- any sorry.  Hypothesis H2 of the reduction
-- is not proved here.
--
-- Proof: `k - 3` prime lies in both sets via
-- `k = (k - 3) + 3` and `k + 2 = (k - 3) + 5`;
-- conversely a common prime `p` would give
-- odd primes `q = k - p` and `q + 2`, with
-- `p, q, q + 2` all different from `3`, but
-- `p + q = k ≡ 2 (mod 3)` forces
-- `p ≡ q ≡ 1 (mod 3)` and hence
-- `q + 2 ≡ 0 (mod 3)`, a contradiction
-- (see `Musemath/OeisA343974.lean`).

namespace OeisA343974H1

open OMA.S_oeis_a343974


/-- The primes occurring in the representations of `k` as a sum of
two odd primes, as defined upstream. -/
def goldbachPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun p =>
    p.Prime ∧ Odd p ∧ (k - p).Prime ∧ Odd (k - p)

private theorem mem_goldbachPrimes {k p : ℕ} :
    p ∈ goldbachPrimes k ↔
      p < k ∧ p.Prime ∧ Odd p ∧ (k - p).Prime ∧ Odd (k - p) := by
  simp [goldbachPrimes]

/-- A prime different from `3` is nonzero modulo `3`. -/
private theorem mod_three_ne_zero {n : ℕ} (hn : n.Prime)
    (h3 : n ≠ 3) : n % 3 ≠ 0 := by
  intro h0
  have hdvd : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
  rcases hn.eq_one_or_self_of_dvd 3 hdvd with h | h
  · norm_num at h
  · exact h3 h.symm

theorem h1 :
    ∀ k : ℕ, 6 ≤ k → Even k →
      ((k - 3).Prime →
        ¬ Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2))) ∧
      (k % 6 = 2 → ¬ (k - 3).Prime →
        Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2))) := by
  intro k hk hkeven
  obtain ⟨t, ht⟩ := hkeven
  have hodd : Odd (k - 3) := ⟨t - 2, by omega⟩
  constructor
  · intro hprime hdisj
    have hmem1 : k - 3 ∈ goldbachPrimes k := by
      rw [mem_goldbachPrimes]
      have h3eq : k - (k - 3) = 3 := by omega
      refine ⟨by omega, hprime, hodd, by rw [h3eq]; norm_num,
        by rw [h3eq]; exact ⟨1, rfl⟩⟩
    have hmem2 : k - 3 ∈ goldbachPrimes (k + 2) := by
      rw [mem_goldbachPrimes]
      have h5 : k + 2 - (k - 3) = 5 := by omega
      refine ⟨by omega, hprime, hodd, by rw [h5]; norm_num,
        by rw [h5]; exact ⟨2, rfl⟩⟩
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  · intro hk6 hk3
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_goldbachPrimes] at hp1 hp2
    obtain ⟨hpk, hpprime, -, hqprime, -⟩ := hp1
    obtain ⟨-, -, -, hrprime, -⟩ := hp2
    set q := k - p with hq_def
    have hpq : p + q = k := by omega
    have hr : k + 2 - p = q + 2 := by omega
    rw [hr] at hrprime
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact hk3 (by simpa [hq_def] using hqprime)
    have hq3 : q ≠ 3 := by
      intro h
      apply hk3
      have : p = k - 3 := by omega
      rwa [this] at hpprime
    have hr3 : q + 2 ≠ 3 := by
      have := hqprime.two_le
      omega
    have h1 := mod_three_ne_zero hpprime hp3
    have h2 := mod_three_ne_zero hqprime hq3
    have h3 := mod_three_ne_zero hrprime hr3
    omega

end OeisA343974H1

theorem OMA.solution : OMA.R_oeis_a343974_R1.H1 :=
  OeisA343974H1.h1

