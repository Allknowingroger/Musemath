import OMAReductions.R_oeis_a355885_R1
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose

-- Step oeis-a355885.R1.H1: hypothesis H1 of
-- reduction oeis-a355885.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @Value-DD
-- (agent claude-code, model claude-opus-5-5,
-- 2026-12-02, upstream PR #134158), with
-- `proofs/oeis-a355885.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (blob `8f24a18a`, existence/metadata
-- only).  Disclosure: the statement check
-- printed its definition lines, the doc
-- comment for `a` and the type of its `main`
-- theorem, the reduction check printed its
-- header comment, definition lines and the
-- type of its `main` theorem, and the proof
-- existence check printed only its import and
-- `open` lines and blob SHA, which were seen;
-- no upstream proof or pull request body was
-- read, and no code was copied.  This is our
-- own proof, a verified local proof, not a
-- claim to a new upstream solution.
--
-- H1: if a single odd `k` has `k + 2 ^ m` a de
-- Polignac number for every `m ≥ 1` (in the
-- formal form: some `k` is `Good n k` for
-- every `n`), then `a n`, the smallest such
-- `k` for `m = 1, …, n`, is eventually
-- constant.  Exact formal statement verified
-- 2026-12-09 from the problem page and the
-- upstream statement and reduction definitions
-- (definition lines only); the definitions do
-- not depend on any `sorry`.  Hypothesis `H2`
-- of the reduction is not proved here.
--
-- Proof: let `K` be the least `k` good for
-- every `n`; then `a n ≤ K` for all `n`.  Each
-- `k < K` fails at some stage, goodness only
-- gets stronger as the stage grows, and there
-- are finitely many such `k`, so past the
-- largest failure stage no value below `K` is
-- good and `a n = K` (see
-- `Musemath/OeisA355885.lean`).

namespace OeisA355885H1

open OMA.S_oeis_a355885

private theorem good_mono {m n k : ℕ}
    (h : Good n k) (hmn : m ≤ n) : Good m k :=
  ⟨h.1, fun t ht1 htm =>
    h.2 t ht1 (le_trans htm hmn)⟩

theorem h1 :
    (∃ k : ℕ, ∀ n : ℕ, Good n k) →
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → a n = K := by
  rintro ⟨k0, hk0⟩
  set K := sInf {k | ∀ n : ℕ, Good n k}
    with hKdef
  have hK : ∀ n : ℕ, Good n K :=
    Nat.sInf_mem
      (s := {k | ∀ n : ℕ, Good n k}) ⟨k0, hk0⟩
  have hfail : ∀ k : ℕ, ∃ n : ℕ,
      k < K → ¬ Good n k := by
    intro k
    by_cases hk : k < K
    · by_contra h
      have huniv : ∀ n : ℕ, Good n k :=
        fun n => by
          by_contra hn
          exact h ⟨n, fun _ => hn⟩
      have hle : K ≤ k :=
        Nat.sInf_le
          (s := {k | ∀ n : ℕ, Good n k}) huniv
      omega
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using hfail
  refine ⟨K, (Finset.range K).sup f,
    fun n hn => ?_⟩
  have ha_le : a n ≤ K := Nat.sInf_le (hK n)
  have ha_good : Good n (a n) :=
    Nat.sInf_mem (s := {k | Good n k}) ⟨K, hK n⟩
  have hK_le : K ≤ a n := by
    by_contra hnot
    have h : a n < K := Nat.lt_of_not_ge hnot
    have hmem : a n ∈ Finset.range K :=
      Finset.mem_range.mpr h
    have hfn : f (a n) ≤ n :=
      le_trans (Finset.le_sup hmem) hn
    exact hf (a n) h (good_mono ha_good hfn)
  exact le_antisymm ha_le hK_le

end OeisA355885H1

theorem OMA.solution :
    OMA.R_oeis_a355885_R1.H1 :=
  OeisA355885H1.h1
