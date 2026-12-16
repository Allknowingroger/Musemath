import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Random-cluster positive correlation on the 4-cycle

Explicitly non-progress subcase of
`random-cluster-connectivity-positive-correlation`: the general
question (every finite graph, `0 < q < 1`) is untouched.  Here the
graph is the 4-cycle `a-b-c-d-a`, the activities are arbitrary
positive reals, and the inequality is proved for every `q > 0`
(in particular `0 < q < 1`), with strict inequality.
-/

namespace RandomClusterC4

/-- Edge subsets of the 4-cycle `a-b-c-d-a`, recorded as
`(ab, bc, cd, da)` presence flags. -/
abbrev EdgeSet := Bool × Bool × Bool × Bool

/-- Number of edges present. -/
def card (A : EdgeSet) : ℕ :=
  (if A.1 then 1 else 0) + (if A.2.1 then 1 else 0) +
  (if A.2.2.1 then 1 else 0) + (if A.2.2.2 then 1 else 0)

/-- Number of connected components of `(V, A)` for the 4-cycle.
Every proper subset of the cycle edges is a forest, so it has
`4 - |A|` components; the full cycle has one component. -/
def components (A : EdgeSet) : ℕ := max 1 (4 - card A)

/-- Random-cluster weight `q ^ k(A) * ∏_{e ∈ A} z_e`, with activities
`z₀, z₁, z₂, z₃` for the edges `ab, bc, cd, da`. -/
def weight (q z₀ z₁ z₂ z₃ : ℝ) (A : EdgeSet) : ℝ :=
  q ^ components A *
    (if A.1 then z₀ else 1) * (if A.2.1 then z₁ else 1) *
    (if A.2.2.1 then z₂ else 1) * (if A.2.2.2 then z₃ else 1)

/-- `a` is connected to `b`: directly, or via the path `a-d-c-b`. -/
def connAB (A : EdgeSet) : Bool :=
  A.1 || (A.2.1 && A.2.2.1 && A.2.2.2)

/-- `c` is connected to `d`: directly, or via the path `c-b-a-d`. -/
def connCD (A : EdgeSet) : Bool :=
  A.2.2.1 || (A.1 && A.2.1 && A.2.2.2)

/-- Sum over all sixteen edge subsets, written out explicitly. -/
def sum16 (f : EdgeSet → ℝ) : ℝ :=
    f (false, false, false, false) +
    f (false, false, false, true) +
    f (false, false, true, false) +
    f (false, false, true, true) +
    f (false, true, false, false) +
    f (false, true, false, true) +
    f (false, true, true, false) +
    f (false, true, true, true) +
    f (true, false, false, false) +
    f (true, false, false, true) +
    f (true, false, true, false) +
    f (true, false, true, true) +
    f (true, true, false, false) +
    f (true, true, false, true) +
    f (true, true, true, false) +
    f (true, true, true, true)

def Z (q z₀ z₁ z₂ z₃ : ℝ) : ℝ := sum16 (weight q z₀ z₁ z₂ z₃)

def Zab (q z₀ z₁ z₂ z₃ : ℝ) : ℝ :=
  sum16 (fun A => if connAB A then weight q z₀ z₁ z₂ z₃ A else 0)

def Zcd (q z₀ z₁ z₂ z₃ : ℝ) : ℝ :=
  sum16 (fun A => if connCD A then weight q z₀ z₁ z₂ z₃ A else 0)

def Zboth (q z₀ z₁ z₂ z₃ : ℝ) : ℝ :=
  sum16 (fun A => if connAB A && connCD A then weight q z₀ z₁ z₂ z₃ A else 0)

/-- Common tail: weights of the five edge sets with at least three
edges, divided by `q`. -/
def tail (z₀ z₁ z₂ z₃ : ℝ) : ℝ :=
  z₀ * z₁ * z₂ * z₃ + z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ +
  z₁ * z₂ * z₃

theorem Z_eq (q z₀ z₁ z₂ z₃ : ℝ) :
    Z q z₀ z₁ z₂ z₃ = q * (q ^ 3 + q ^ 2 * (z₀ + z₁ + z₂ + z₃) +
      q * (z₀ * z₁ + z₀ * z₂ + z₀ * z₃ + z₁ * z₂ + z₁ * z₃ + z₂ * z₃) +
      tail z₀ z₁ z₂ z₃) := by
  simp [Z, sum16, weight, components, card, tail]
  ring

theorem Zab_eq (q z₀ z₁ z₂ z₃ : ℝ) :
    Zab q z₀ z₁ z₂ z₃ = q * (q ^ 2 * z₀ + q * z₀ * (z₁ + z₂ + z₃) +
      tail z₀ z₁ z₂ z₃) := by
  simp [Zab, sum16, weight, connAB, components, card, tail]
  ring

theorem Zcd_eq (q z₀ z₁ z₂ z₃ : ℝ) :
    Zcd q z₀ z₁ z₂ z₃ = q * (q ^ 2 * z₂ + q * z₂ * (z₀ + z₁ + z₃) +
      tail z₀ z₁ z₂ z₃) := by
  simp [Zcd, sum16, weight, connCD, components, card, tail]
  ring

theorem Zboth_eq (q z₀ z₁ z₂ z₃ : ℝ) :
    Zboth q z₀ z₁ z₂ z₃ = q * (q * z₀ * z₂ + tail z₀ z₁ z₂ z₃) := by
  simp [Zboth, sum16, weight, connAB, connCD, components, card, tail]
  ring

/-- Exact difference, as an explicit polynomial. -/
theorem diff_eq (q z₀ z₁ z₂ z₃ : ℝ) :
    Zboth q z₀ z₁ z₂ z₃ * Z q z₀ z₁ z₂ z₃ -
      Zab q z₀ z₁ z₂ z₃ * Zcd q z₀ z₁ z₂ z₃ =
    q ^ 3 * z₁ * z₃ *
      (q ^ 2 * z₀ * z₂ + q ^ 2 * z₀ + q ^ 2 * z₂ +
       q * z₀ * z₁ * z₂ + q * z₀ * z₁ + q * z₀ * z₂ * z₃ +
       q * z₀ * z₂ + q * z₀ * z₃ + q * z₁ * z₂ + q * z₂ * z₃ +
       tail z₀ z₁ z₂ z₃) := by
  rw [Z_eq, Zab_eq, Zcd_eq, Zboth_eq]
  simp only [tail]
  ring

/-- Positive correlation on the 4-cycle, strict, for every `q > 0`
and positive activities. -/
theorem positive_correlation {q z₀ z₁ z₂ z₃ : ℝ}
    (hq : 0 < q) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hz₃ : 0 < z₃) :
    Zab q z₀ z₁ z₂ z₃ * Zcd q z₀ z₁ z₂ z₃ <
      Zboth q z₀ z₁ z₂ z₃ * Z q z₀ z₁ z₂ z₃ := by
  have htail : 0 < tail z₀ z₁ z₂ z₃ := by
    simp only [tail]; positivity
  have hdiff : 0 < Zboth q z₀ z₁ z₂ z₃ * Z q z₀ z₁ z₂ z₃ -
      Zab q z₀ z₁ z₂ z₃ * Zcd q z₀ z₁ z₂ z₃ := by
    rw [diff_eq]; positivity
  linarith

/-- The brief's non-strict form, for `0 < q < 1`. -/
theorem positive_correlation_of_lt_one {q z₀ z₁ z₂ z₃ : ℝ}
    (hq0 : 0 < q) (_hq1 : q < 1)
    (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hz₃ : 0 < z₃) :
    Zab q z₀ z₁ z₂ z₃ * Zcd q z₀ z₁ z₂ z₃ ≤
      Zboth q z₀ z₁ z₂ z₃ * Z q z₀ z₁ z₂ z₃ :=
  le_of_lt (positive_correlation hq0 hz₀ hz₁ hz₂ hz₃)

end RandomClusterC4
