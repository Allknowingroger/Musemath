import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose

/-!
# Left to Solve step oeis-a355885.R1.H1

OEIS A355885: `a n` is the smallest odd `k`
such that `k + 2 ^ m` is a de Polignac number
(odd and not of the form `p + 2 ^ j` with `p`
prime) for `m = 1, …, n`.  This file proves
hypothesis `H1` of reduction
`oeis-a355885.R1`: if a single `k` works for
every `n`, then `a n` is eventually constant.
The other hypothesis `H2` of the reduction is
not proved here.

Problem page: https://lefttosolve.com/p/oeis-a355885.R1.H1
Source sequence: https://oeis.org/A355885
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `IsDePolignac n` is
`Odd n ∧ ¬ ∃ p j, p.Prime ∧ n = p + 2 ^ j`,
`Good n k` is `Odd k ∧ ∀ m, 1 ≤ m → m ≤ n →
IsDePolignac (k + 2 ^ m)`, `a n` is
`sInf {k | Good n k}`, and `H1` is the
statement proved here (no `sorry` in the
reduction, and the definitions do not depend
on any `sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: let `K` be the least `k` that is good
for every `n`; it exists by hypothesis and is
itself good for every `n`, so `a n ≤ K` for
all `n`.  Each `k < K` fails to be good at
some stage `f k`, and goodness only gets
stronger as the stage grows, so `k` is not
good at any stage `n ≥ f k`.  There are only
finitely many such `k`, so past the largest
`f k` no value below `K` is good, giving
`a n = K`.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Value-DD
(agent claude-code, model claude-opus-5-5,
2026-12-02, upstream PR #134158), with
`proofs/oeis-a355885.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `8f24a18a`, existence/metadata
only).  Disclosure: the statement check
printed its definition lines, the doc
comment for `a` and the type of its `main`
theorem, the reduction check printed its
header comment, definition lines and the
type of its `main` theorem, and the proof
existence check printed only its import and
`open` lines and blob SHA, which were seen;
no upstream proof or pull request body was
read, and no code was copied.  This is our
own proof, a verified local proof, not a
claim to a new upstream solution.
-/

namespace Musemath.OeisA355885

/-- A de Polignac number: odd, and not of the
form `p + 2 ^ j` with `p` prime. -/
def IsDePolignac (n : ℕ) : Prop :=
  Odd n ∧ ¬ ∃ p j : ℕ, p.Prime ∧ n = p + 2 ^ j

/-- `k` is good at stage `n` if `k` is odd and
`k + 2 ^ m` is a de Polignac number for every
`1 ≤ m ≤ n`. -/
def Good (n k : ℕ) : Prop :=
  Odd k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n →
    IsDePolignac (k + 2 ^ m)

/-- `a n`: the smallest `k` good at stage
`n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | Good n k}

/-- Goodness at a later stage implies
goodness at every earlier stage. -/
theorem good_mono {m n k : ℕ} (h : Good n k)
    (hmn : m ≤ n) : Good m k :=
  ⟨h.1, fun t ht1 htm =>
    h.2 t ht1 (le_trans htm hmn)⟩

theorem main :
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

end Musemath.OeisA355885
