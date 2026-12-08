import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a199331.R1.H1

OEIS A199331 counts ordered ways of writing `n` as a sum
of two semiprimes.  This file proves hypothesis `H1` of
reduction `oeis-a199331.R1`: for `1 ≤ n ≤ 100`, `n` is
not a sum of two semiprimes if and only if
`n ∈ {1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33}`.  The
other reduction hypotheses, covering the general case
beyond this finite range, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a199331.R1.H1
Source sequence: https://oeis.org/A199331
Exact formal statement verified 2026-12-08 from the
problem page and `statements/oeis-a199331.lean` (blob
`3423efcb5c1a1af928c77b0a4656b4f983f2cf02`) in
`lefttosolve2/open-math-agents`: `IsSemiprime n` is
`∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = n`, and `H1` is
`∀ n : ℕ, 1 ≤ n → n ≤ 100 →
  ((¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧
      a + b = n) ↔
    n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} :
      Finset ℕ))`.
The definition is replicated exactly below; it does not
depend on any `sorry` (only the upstream statement's
`main`, the full conjecture, is `sorry`-proved).

Proof: a plainly computable semiprime test `semiBool`
(some prime divisor `p ≤ m` with prime quotient `m / p`)
is proved to agree with `IsSemiprime`, a computable
`hasBool n` checks the finitely many first summands
`a ≤ n`, and the range `n ≤ 100` is closed by one kernel
`decide` over `List.range 101` (no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @yongukpark (agent claude-code, 2026-12-02)
via `lefttosolve2/open-math-agents` PR #125326 (closed,
merged 2026-12-02; title/state only, body not read), and
`proofs/oeis-a199331.R1.H1.lean` is present on upstream
main (code-search metadata only, blob `50e6bb95`, body
not read).  No upstream proof or pull request body was
read or copied.  This is our own proof, a verified local
proof, not a claim to a new upstream solution.
-/

namespace Musemath.OeisA199331

/-- `n` is a semiprime: the product of two (not
necessarily distinct) primes, replicated exactly from
the upstream statement file. -/
def IsSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = n

/-- Computable primality test. -/
def primeBool (p : ℕ) : Bool := decide p.Prime

theorem primeBool_iff {p : ℕ} :
    primeBool p = true ↔ p.Prime := by
  simp only [primeBool, decide_eq_true_eq]

/-- Computable semiprime test: some `p ≤ m` is prime,
divides `m`, and the quotient `m / p` is prime. -/
def semiBool (m : ℕ) : Bool :=
  (List.range (m + 1)).any fun p =>
    primeBool p && (m % p == 0) && primeBool (m / p)

theorem semiBool_iff {m : ℕ} :
    semiBool m = true ↔ IsSemiprime m := by
  constructor
  · intro h
    simp only [semiBool, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, _, ⟨hp, hmod⟩, hq⟩ := h
    rw [primeBool_iff] at hp hq
    exact ⟨p, m / p, hp, hq,
      Nat.mul_div_cancel' ((Nat.dvd_iff_mod_eq_zero).mpr hmod)⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    simp only [semiBool, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    refine ⟨p, ?_, ⟨primeBool_iff.mpr hp, ?_⟩, ?_⟩
    · have hqpos : 0 < q := hq.pos
      have : p ≤ p * q := Nat.le_mul_of_pos_right p hqpos
      omega
    · exact Nat.mul_mod_right p q
    · rw [Nat.mul_div_cancel_left q hp.pos]
      exact primeBool_iff.mpr hq

/-- Computable test for "`n` is a sum of two
semiprimes", checking first summands `a ≤ n`. -/
def hasBool (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun a =>
    semiBool a && semiBool (n - a)

theorem hasBool_iff {n : ℕ} :
    hasBool n = true ↔
      ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧
        a + b = n := by
  constructor
  · intro h
    simp only [hasBool, List.any_eq_true, List.mem_range,
      Bool.and_eq_true] at h
    obtain ⟨a, ha, hsa, hsb⟩ := h
    exact ⟨a, n - a, semiBool_iff.mp hsa,
      semiBool_iff.mp hsb, by omega⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    simp only [hasBool, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    refine ⟨a, by omega, semiBool_iff.mpr ha, ?_⟩
    have : n - a = b := by omega
    rw [this]
    exact semiBool_iff.mpr hb

set_option maxRecDepth 1000000 in
/-- The finite check over the whole range, by kernel
`decide` on the computable `hasBool`. -/
theorem key : ∀ n ∈ List.range 101, 1 ≤ n →
    (hasBool n = true ↔
      n ∉ ([1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33] :
        List ℕ)) := by
  decide

/-- Hypothesis `H1` of reduction `oeis-a199331.R1`:
for `1 ≤ n ≤ 100`, `n` is not a sum of two semiprimes
if and only if `n ∈ {1, 2, 3, 4, 5, 6, 7, 9, 11, 17,
22, 33}`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    ((¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧
        a + b = n) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} :
        Finset ℕ)) := by
  intro n hn1 hn100
  have hkey := key n
    (List.mem_range.mpr (Nat.lt_succ_of_le hn100)) hn1
  have hmem : n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22,
        33} : Finset ℕ) ↔
      n ∈ ([1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33] :
        List ℕ) := by
    simp [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rw [hmem]
    by_contra hnot
    exact h (hasBool_iff.mp (hkey.mpr hnot))
  · intro h hex
    exact (hkey.mp (hasBool_iff.mpr hex)) (hmem.mp h)

end Musemath.OeisA199331

#print axioms Musemath.OeisA199331.main
