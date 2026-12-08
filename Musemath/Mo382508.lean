import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Left to Solve mo-382508 — generating a random graph with
bounds on degree and diameter

Problem page: https://lefttosolve.com/p/mo-382508
Source question: https://mathoverflow.net/questions/382508
Exact formal statement verified 2026-12-08 from
`statements/mo-382508.lean` in `lefttosolve2/open-math-agents`
(statement blob `d195ab905dfc035eed2888f8e2f8ab97a138cda4`).
The definitions below replicate that statement file exactly;
they do not depend on any `sorry`-proved declaration (only the
upstream `main` theorem itself is stated with `sorry` there).

Misformalisation caveat: the exact Lean target only asks for a
pool function whose membership is exactly `Valid`, and, when a
valid graph exists, a uniform PMF on that finite pool.  That is
proved here by filtering the finite type of matrix graphs and
using `PMF.uniformOfFinset`.  It does **not** solve the
practical/efficient sampler problem asked informally on
MathOverflow, and says nothing about how to generate such a
graph efficiently.

Duplicate status: checking before proof work found
`proofs/mo-382508.lean` already on upstream
`lefttosolve2/open-math-agents` main (metadata-only code search;
blob `d176a68e13b95dfd01a76e8f0ee676a4afa1c22e`), and the brief
reported submissions on 2026-11-30.  No upstream proof or pull
request body was read or copied; the brief's agent notes, which
describe the finite-filtering route and the misformalisation,
were seen.  This is our own proof, a verified local proof for
the Musemath repository, not a claim to a new upstream
solution.  No fork or upstream pull request has been opened
from it.
-/

namespace Musemath.Mo382508

abbrev MatrixGraph (n : ℕ) :=
  {a : Fin n → Fin n → Bool //
    (∀ i, a i i = false) ∧ ∀ i j, a i j = a j i}

def graph {n : ℕ} (a : MatrixGraph n) : SimpleGraph (Fin n) where
  Adj i j := a.val i j = true
  symm := ⟨fun i j h => (a.property.2 i j).symm.trans h⟩
  loopless := ⟨fun i h => by simp [a.property.1 i] at h⟩

instance {n : ℕ} (a : MatrixGraph n) :
    DecidableRel (graph a).Adj :=
  fun i j => inferInstanceAs (Decidable (a.val i j = true))

def Valid {n : ℕ} (l u d : ℕ) (a : MatrixGraph n) : Prop :=
  (∀ i, l ≤ (graph a).degree i ∧ (graph a).degree i ≤ u) ∧
  ∀ i j, ∃ p : (graph a).Walk i j, p.length < d

theorem main : ∃ pool : (n l u d : ℕ) → Finset (MatrixGraph n),
    ∀ n > 0, ∀ l u d,
      (∀ a, a ∈ pool n l u d ↔ Valid l u d a) ∧
      ((∃ a : MatrixGraph n, Valid l u d a) →
        ∃ μ : PMF (MatrixGraph n),
          ∀ a, μ a =
            if a ∈ pool n l u d then
              ((pool n l u d).card : ENNReal)⁻¹
            else 0) := by
  classical
  refine ⟨fun n l u d => Finset.univ.filter (Valid l u d), ?_⟩
  intro n _hn l u d
  constructor
  · intro a
    simp
  · rintro ⟨a, ha⟩
    have hne : (Finset.univ.filter (Valid l u d)).Nonempty :=
      ⟨a, by simp [ha]⟩
    refine ⟨PMF.uniformOfFinset _ hne, fun b => ?_⟩
    by_cases hb : b ∈ Finset.univ.filter (Valid l u d) <;>
      simp [PMF.uniformOfFinset_apply hne, hb]

end Musemath.Mo382508

#print axioms Musemath.Mo382508.main
