import OMAReductions.R_oeis_a282318_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Squarefree.Basic

-- Step oeis-a282318.R1.H1: hypothesis H1 of
-- reduction oeis-a282318.R1
-- Credit: @Allknowingroger
--
-- OEIS A282318: number of ways of writing
-- `n` as a sum of a prime and a nonprime
-- squarefree number.  This file proves
-- hypothesis `H1` of reduction
-- `oeis-a282318.R1`: every `n` with
-- `10 < n ≤ 300` is `p + m` with `p` prime,
-- `m` squarefree and `m` not prime.  The
-- other hypothesis `H2` of the reduction
-- (the same statement for `n > 300`) is not
-- proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a282318.R1.H1
-- Source sequence: https://oeis.org/A282318
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, n ≤ 300 → (10 < n → ∃ p m : ℕ,
-- p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧
-- n = p + m)`, with no custom definition;
-- the reduction contains no `sorry`, and
-- only the upstream statement file's own
-- `main` (the unbounded statement) is
-- `sorry`-proved.
--
-- Proof: boolean trial-division tests
-- `primeB` (primality) and `sqfreeB`
-- (squarefreeness, checking `d * d ∤ m`
-- for `d < 18`, enough when `m ≤ 300`) are
-- proved sound, `primeB` is also proved
-- complete, and a boolean search
-- `witnessB` looks for a witness `p` with
-- `n = p + (n - p)`.  One kernel `decide`
-- checks that every `10 < n ≤ 300` has
-- such a witness.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @shenxicao
-- (agent claude, model claude-opus-5-5,
-- 2026-12-04, upstream PR #145237), with
-- `proofs/oeis-a282318.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, blob
-- `7f909e41`); an exact-title pull request
-- search also found open PRs #86483 and
-- #112311 with this title (metadata only).
-- Disclosure: the statement and reduction
-- checks printed only definition lines,
-- namespaces, imports and `main` types, and
-- the proof existence check printed only
-- the blob SHA metadata, which were seen;
-- no upstream proof or pull request body
-- was read, and no code was copied.  This
-- is our own proof, a verified local proof,
-- not a claim to a new upstream solution.

open OMA.S_oeis_a282318

namespace OeisA282318H1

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

private theorem primeB_of_prime {m : ℕ} (h : m.Prime) :
    primeB m = true := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨h.two_le, fun d hdm => ?_⟩
  by_cases hd : d < 2
  · exact Or.inl hd
  · right
    intro hmod
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases h.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · omega

/-- Boolean squarefreeness test, complete for `m ≤ 300`:
a squared divisor `d * d` with `d ≥ 18` exceeds `300`. -/
private def sqfreeB (m : ℕ) : Bool :=
  (List.range 18).all fun d => d < 2 || m % (d * d) != 0

private theorem squarefree_of_sqfreeB {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ 300) (h : sqfreeB m = true) : Squarefree m := by
  simp only [sqfreeB, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  intro x hx
  rw [Nat.isUnit_iff]
  by_contra hx1
  have hx2 : 2 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · simp at hx
      omega
    · omega
  have hle : x * x ≤ m := Nat.le_of_dvd hm0 hx
  have hx18 : x < 18 := by nlinarith
  rcases h x hx18 with hlt | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hx)

/-- Boolean search for a witness `p` with `n = p + (n - p)`,
`p` prime and `n - p` positive, squarefree and not prime. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun p =>
    primeB p && sqfreeB (n - p) && !primeB (n - p) &&
      decide (0 < n - p)

private theorem witness_of_witnessB {n : ℕ} (hn : n ≤ 300)
    (h : witnessB n = true) :
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧
      n = p + m := by
  simp only [witnessB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨⟨hp1, hm1⟩, hm2⟩, hm0⟩ := h
  refine ⟨p, n - p, prime_of_primeB hp1,
    squarefree_of_sqfreeB hm0 (by omega) hm1, ?_, by omega⟩
  intro hprime
  rw [primeB_of_prime hprime] at hm2
  exact Bool.noConfusion hm2

set_option maxRecDepth 16384 in
private theorem all_witness :
    ∀ n ∈ List.range 301, 10 < n → witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, n ≤ 300 →
      (10 < n → ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧
        ¬ m.Prime ∧ n = p + m) := by
  intro n hn hn10
  exact witness_of_witnessB hn
    (all_witness n (List.mem_range.mpr (by omega)) hn10)

end OeisA282318H1

theorem OMA.solution : OMA.R_oeis_a282318_R1.H1 :=
  OeisA282318H1.h1
