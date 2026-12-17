import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Zhang–Yeung inequality: additive and conditional subcases

Explicitly non-progress subcase of
`quantum-zhang-yeung-inequality-von-neumann-entropy`: whether
`2I(C:D) ≤ I(A:B) + I(A:CD) + 3I(C:D|A) + I(C:D|B)` holds for the
von Neumann entropies of the marginals of *every* four-party quantum
state is untouched, and no entropy inequality for arbitrary states is
claimed here.

What is proved, for an abstract entropy function `S` on subsets of
the four parties with `I` and conditional `I` defined exactly as in
the brief, is:

* if `S` is additive over parties — the entropy profile of a product
  state — then every mutual information and conditional mutualInfo
  information between disjoint subsystems vanishes, so Zhang–Yeung
  holds with equality (`zhangYeung_additive`), including the uniform
  profile `S(X) = |X| log 2` of four maximally mixed qubits
  (`zhangYeung_uniform`);
* if `I(C:D) = 0` and the four right-hand mutual informations are
  nonnegative, then it holds (`zhangYeung_of_independent`);
* if conditioning on `A` and on `B` each does not decrease `I(C:D)`,
  with the stated nonnegativity hypotheses, then it holds
  (`zhangYeung_of_conditioning`).
-/

namespace QuantumZhangYeung

open Finset

/-- The four parties. -/
abbrev Party := Fin 4

/-- Party `A`. -/
def A : Finset Party := {0}

/-- Party `B`. -/
def B : Finset Party := {1}

/-- Party `C`. -/
def C : Finset Party := {2}

/-- Party `D`. -/
def D : Finset Party := {3}

/-- Mutual information `I(X:Y) = S(X) + S(Y) - S(XY)`, as in the brief. -/
def mutualInfo (S : Finset Party → ℝ) (X Y : Finset Party) : ℝ :=
  S X + S Y - S (X ∪ Y)

/-- Conditional mutual information
`I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)`, as in the brief. -/
def condMutualInfo (S : Finset Party → ℝ) (X Y Z : Finset Party) : ℝ :=
  S (X ∪ Z) + S (Y ∪ Z) - S (X ∪ Y ∪ Z) - S Z

/-- The Zhang–Yeung inequality for an abstract entropy function `S`. -/
def zhangYeung (S : Finset Party → ℝ) : Prop :=
  2 * mutualInfo S C D ≤
    mutualInfo S A B + mutualInfo S A (C ∪ D)
      + 3 * condMutualInfo S C D A + condMutualInfo S C D B

/-- The additive entropy profile with per-party entropies `s`:
the profile of a product state. -/
def additiveEntropy (s : Party → ℝ) (X : Finset Party) : ℝ :=
  ∑ i ∈ X, s i

/-- For an additive entropy profile, disjoint subsystems have zero
mutual information. -/
theorem mutual_additive_of_disjoint (s : Party → ℝ)
    {X Y : Finset Party} (h : Disjoint X Y) :
    mutualInfo (additiveEntropy s) X Y = 0 := by
  unfold mutualInfo additiveEntropy
  rw [sum_union h]
  ring

/-- For an additive entropy profile, pairwise disjoint subsystems
have zero conditional mutual information. -/
theorem condMutual_additive_of_disjoint (s : Party → ℝ)
    {X Y Z : Finset Party} (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) :
    condMutualInfo (additiveEntropy s) X Y Z = 0 := by
  have hXYZ : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr ⟨hXZ, hYZ⟩
  unfold condMutualInfo additiveEntropy
  rw [sum_union hXZ, sum_union hYZ, sum_union hXYZ, sum_union hXY]
  ring

theorem disjoint_AB : Disjoint A B := by decide
theorem disjoint_CD : Disjoint C D := by decide
theorem disjoint_CA : Disjoint C A := by decide
theorem disjoint_DA : Disjoint D A := by decide
theorem disjoint_CB : Disjoint C B := by decide
theorem disjoint_DB : Disjoint D B := by decide
theorem disjoint_A_CD : Disjoint A (C ∪ D) := by decide

/-- Zhang–Yeung holds (with equality, both sides being `0`) for every
additive entropy profile, i.e. for product states. -/
theorem zhangYeung_additive (s : Party → ℝ) :
    zhangYeung (additiveEntropy s) := by
  unfold zhangYeung
  rw [mutual_additive_of_disjoint s disjoint_CD,
    mutual_additive_of_disjoint s disjoint_AB,
    mutual_additive_of_disjoint s disjoint_A_CD,
    condMutual_additive_of_disjoint s disjoint_CD disjoint_CA disjoint_DA,
    condMutual_additive_of_disjoint s disjoint_CD disjoint_CB disjoint_DB]
  norm_num

/-- The uniform profile `S(X) = |X| log 2`, as for four maximally
mixed qubits. -/
theorem additiveEntropy_uniform (X : Finset Party) :
    additiveEntropy (fun _ => Real.log 2) X = X.card * Real.log 2 := by
  simp [additiveEntropy, sum_const, nsmul_eq_mul]

/-- Zhang–Yeung for the uniform entropy profile. -/
theorem zhangYeung_uniform :
    zhangYeung (additiveEntropy fun _ => Real.log 2) :=
  zhangYeung_additive _

/-- If `C` and `D` are independent (`I(C:D) = 0`) and the four
right-hand mutual informations are nonnegative, Zhang–Yeung holds. -/
theorem zhangYeung_of_independent (S : Finset Party → ℝ)
    (hCD : mutualInfo S C D = 0)
    (hAB : 0 ≤ mutualInfo S A B)
    (hACD : 0 ≤ mutualInfo S A (C ∪ D))
    (hA : 0 ≤ condMutualInfo S C D A)
    (hB : 0 ≤ condMutualInfo S C D B) :
    zhangYeung S := by
  unfold zhangYeung
  linarith

/-- If conditioning on `A` and on `B` each does not decrease
`I(C:D)`, and `I(A:B)`, `I(A:CD)` and `I(C:D|A)` are nonnegative,
then Zhang–Yeung holds. -/
theorem zhangYeung_of_conditioning (S : Finset Party → ℝ)
    (hA : mutualInfo S C D ≤ condMutualInfo S C D A)
    (hB : mutualInfo S C D ≤ condMutualInfo S C D B)
    (hAB : 0 ≤ mutualInfo S A B)
    (hACD : 0 ≤ mutualInfo S A (C ∪ D))
    (hcondA : 0 ≤ condMutualInfo S C D A) :
    zhangYeung S := by
  unfold zhangYeung
  linarith

#print axioms mutual_additive_of_disjoint
#print axioms condMutual_additive_of_disjoint
#print axioms zhangYeung_additive
#print axioms additiveEntropy_uniform
#print axioms zhangYeung_uniform
#print axioms zhangYeung_of_independent
#print axioms zhangYeung_of_conditioning

end QuantumZhangYeung
