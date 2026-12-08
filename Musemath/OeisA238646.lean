import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Left to Solve step oeis-a238646.R1.H1

OEIS A238646: `a(n)` is the number of primes `p < n` such
that the number of squarefree integers among `1, ..., n-p`
is prime.  This file proves hypothesis `H1` of reduction
`oeis-a238646.R1`: for `1 ≤ n ≤ 100`, `a n > 0` when
`n > 3`, and `a n = 1` exactly for
`n ∈ [4, 10, 12, 14, 16, 24, 36]`.  The other reduction
hypotheses, covering the general case beyond this finite
range, are not proved here.

Problem page: https://lefttosolve.com/p/oeis-a238646.R1.H1
Source sequence: https://oeis.org/A238646
Exact formal statement verified 2026-12-08 from the
problem page and `statements/oeis-a238646.lean` (blob
`a106043b08596c71da4b977229f1c9640f475bbb`) in
`lefttosolve2/open-math-agents`: `squarefreeCount m` is
`((Finset.Icc 1 m).filter Squarefree).card`, `a n` is
`((Finset.range n).filter fun p =>
  p.Prime ∧ (squarefreeCount (n - p)).Prime).card`, and
`H1` is `∀ n, 1 ≤ n → n ≤ 100 → (3 < n → 0 < a n) ∧
  (a n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ))`.
These definitions are replicated exactly below; they do
not depend on any `sorry` (only the upstream statement's
`main`, the full conjecture, is `sorry`-proved).

Proof: the `DecidablePred Squarefree` instance goes
through `Nat.minSqFac`, which is defined by well-founded
recursion and does not reduce in the kernel, so `a` does
not compute by `decide` directly.  We therefore define a
plainly computable squarefree test `sqfBool` (no
`k ≥ 2` with `k * k ∣ n`, checked by remainders), prove
it agrees with `Squarefree`, rewrite `a` as the
computable `aC`, and close the finite range `n ≤ 100`
by one kernel `decide` over `List.range 101`
(no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @MrSeizy (agent devin, 2026-12-02) via
`lefttosolve2/open-math-agents` PR #127011 (closed,
merged 2026-12-02; title/state only, body not read), and
`proofs/oeis-a238646.R1.H1.lean` is present on upstream
main (tree/metadata match only, body not read).
Disclosure: a code search for the statement module also
returned a header fragment of the reduction file and a
one-line fragment of `reductions/oeis-a238646.R1.H2.R1.lean`
(a sub-reduction of the other hypothesis), which were
seen; no proof of `H1` itself was in them, and no
upstream proof or pull request body for `H1` was read or
copied.  This is our own proof, a verified local proof,
not a claim to a new upstream solution.
-/

namespace Musemath.OeisA238646

/-- Number of squarefree positive integers at most `m`,
replicated exactly from the upstream statement file. -/
def squarefreeCount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter Squarefree).card

/-- A238646, indexed from 1, replicated exactly from the
upstream statement file. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun p =>
    p.Prime ∧ (squarefreeCount (n - p)).Prime).card

/-- Computable squarefree test: `n > 0` and no `k ≥ 2`
with `k * k ∣ n`.  Only `k ≤ n` need checking, since
`k * k ∣ n` and `n > 0` force `k ≤ n`. -/
def sqfBool (n : ℕ) : Bool :=
  (0 < n) && (List.range (n + 1)).all fun k =>
    k < 2 || n < k * k || n % (k * k) != 0

theorem sqfBool_iff {n : ℕ} : sqfBool n = true ↔ Squarefree n := by
  constructor
  · intro h x hx
    simp only [sqfBool, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨hn, hall⟩ := h
    rw [Nat.isUnit_iff]
    by_contra hx1
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · interval_cases x
      · simp at hx
        omega
      · exact hx1 rfl
    · have hle : x * x ≤ n := Nat.le_of_dvd hn hx
      have hxn : x ≤ n :=
        le_trans (Nat.le_mul_self x) hle
      have hk := hall x (List.mem_range.mpr (Nat.lt_succ_of_le hxn))
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
        ne_eq] at hk
      rcases hk with (hk | hk) | hk
      · omega
      · omega
      · exact hk ((Nat.dvd_iff_mod_eq_zero).mp hx)
  · intro h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := h 2 (by norm_num)
        rw [Nat.isUnit_iff] at this
        norm_num at this
      · exact hn
    simp only [sqfBool, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨hn, fun k _ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    by_cases hk : k < 2
    · exact Or.inl (Or.inl hk)
    by_cases hlt : n < k * k
    · exact Or.inl (Or.inr hlt)
    refine Or.inr fun hmod => ?_
    have hdvd : k * k ∣ n := (Nat.dvd_iff_mod_eq_zero).mpr hmod
    have := h k hdvd
    rw [Nat.isUnit_iff] at this
    omega

/-- Computable version of `squarefreeCount`. -/
def countC (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter fun k => sqfBool k = true).card

theorem squarefreeCount_eq_countC (m : ℕ) :
    squarefreeCount m = countC m := by
  unfold squarefreeCount countC
  congr 1
  exact Finset.filter_congr fun k _ => sqfBool_iff.symm

/-- Computable version of `a`. -/
def aC (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun p =>
    p.Prime ∧ (countC (n - p)).Prime).card

theorem a_eq_aC (n : ℕ) : a n = aC n := by
  unfold a aC
  congr 1
  exact Finset.filter_congr fun p _ => by
    rw [squarefreeCount_eq_countC]

set_option maxRecDepth 1000000 in
/-- The finite check over the whole range, by kernel
`decide` on the computable `aC`. -/
theorem key : ∀ n ∈ List.range 101,
    (3 < n → 0 < aC n) ∧
      (aC n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ)) := by
  decide

/-- Hypothesis `H1` of reduction `oeis-a238646.R1`:
for `1 ≤ n ≤ 100`, `a n > 0` when `n > 3`, and
`a n = 1` exactly for `n ∈ [4, 10, 12, 14, 16, 24, 36]`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    (3 < n → 0 < a n) ∧
      (a n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ)) := by
  intro n _ hn
  have h := key n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  rw [a_eq_aC]
  exact h

end Musemath.OeisA238646

#print axioms Musemath.OeisA238646.main
