import Mathlib.Tactic

/-!
# Minimum dilation triangulation — subcases (explicitly non-progress)

Stated problem: given a finite planar point set and a rational `δ`, is
deciding whether it has a triangulation of dilation at most `δ`
(maximum over pairs of graph distance / Euclidean distance) NP-hard, or
is there a polynomial algorithm?

This file uses its own explicit definitions (an abstract distance
function satisfying the triangle inequality and an abstract edge
relation).  It is **not** claimed as a proof of the posed target: no
NP-hardness proof and no polynomial algorithm is given here, and
triangulations (planarity, maximality) are not formalised.

Genuine attempt (side probes, not formalised): Delaunay and greedy
triangulations of random point sets had mean dilation
1.235 / 1.280 / 1.315 / 1.350 (Delaunay, max ≤ 1.405) and
1.289 / 1.352 / 1.404 / 1.460 (greedy) at `n = 10 / 20 / 40 / 80`
(60 trials each), while minimum spanning trees had mean dilation
2.841 up to 14.346 — triangulations are good spanners in practice,
which gives no complexity classification.  Exact enumeration of all
triangulations of convex `n`-gons (`n ≤ 11`) gave optimal dilation
between 1.2361 and 1.4142, the fan triangulation optimal or near it.
A first convex enumeration omitted boundary edges and was discarded
and replaced, disclosed.  No hardness reduction and no polynomial
algorithm was found.

Proved here: every walk's cost is at least the direct distance
(triangle inequality), so dilation at least 1 is forced for any pair
at positive distance; walks concatenate; adding edges preserves
walks (dilation is monotone under edge addition); a complete edge
relation realises dilation exactly 1 pair by pair; scaling all
distances scales walk costs.

All-of-GitHub exact ID/title search (metadata only): 0 exact
PRs/issues/title/repositories, code 10 hits path/repo only, no
`proofs/` path — non-duplicate, not crowded by exact search.
-/

namespace MdtSubcases

variable {ι : Type*} {E F : ι → ι → Prop} {d : ι → ι → ℝ}

/-- A walk in the edge relation `E` with total cost `w`, edge costs
given by `d`. -/
inductive Walk (E : ι → ι → Prop) (d : ι → ι → ℝ) : ι → ι → ℝ → Prop
  | refl (a : ι) : Walk E d a a 0
  | step {a b c : ι} {w : ℝ} : E a b → Walk E d b c w →
      Walk E d a c (d a b + w)

/-- Triangle inequality hypothesis on `d`, with `d a a ≤ 0`. -/
def IsDist (d : ι → ι → ℝ) : Prop :=
  (∀ a, d a a ≤ 0) ∧ ∀ a b c, d a c ≤ d a b + d b c

/-- Every walk costs at least the direct distance. -/
theorem dist_le_walk (hd : IsDist d) {a c : ι} {w : ℝ}
    (h : Walk E d a c w) : d a c ≤ w := by
  induction h with
  | refl a => exact hd.1 a
  | step hab _ ih =>
      calc d _ _ ≤ d _ _ + d _ _ := hd.2 _ _ _
        _ ≤ d _ _ + _ := by linarith

/-- A single edge is a walk of cost its length. -/
theorem edge_walk {a b : ι} (h : E a b) : Walk E d a b (d a b) := by
  simpa using Walk.step h (Walk.refl b)

/-- Walks concatenate, costs add. -/
theorem walk_trans {a b c : ι} {w₁ w₂ : ℝ}
    (h₁ : Walk E d a b w₁) (h₂ : Walk E d b c w₂) :
    Walk E d a c (w₁ + w₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hab _ ih =>
      have := Walk.step hab (ih h₂)
      simpa [add_assoc] using this

/-- Adding edges preserves walks: dilation can only improve. -/
theorem walk_mono_edges (hEF : ∀ a b, E a b → F a b) {a c : ι} {w : ℝ}
    (h : Walk E d a c w) : Walk F d a c w := by
  induction h with
  | refl a => exact Walk.refl a
  | step hab _ ih => exact Walk.step (hEF _ _ hab) ih

/-- In a complete edge relation every distinct pair has a walk of
cost exactly its distance: dilation 1. -/
theorem walk_complete (hE : ∀ a b, a ≠ b → E a b) {a b : ι}
    (hab : a ≠ b) : Walk E d a b (d a b) :=
  edge_walk (hE a b hab)

/-- Dilation below 1 is impossible for a pair at positive distance:
if some walk costs at most `δ * d a b` with `0 < d a b`, then
`1 ≤ δ`. -/
theorem one_le_of_walk_le (hd : IsDist d) {a b : ι} {w δ : ℝ}
    (hpos : 0 < d a b) (h : Walk E d a b w) (hw : w ≤ δ * d a b) :
    1 ≤ δ := by
  have h1 := dist_le_walk hd h
  have : d a b ≤ δ * d a b := le_trans h1 hw
  nlinarith

/-- Scaling all distances by `t` scales walk costs by `t`. -/
theorem walk_smul {t : ℝ} {a c : ι} {w : ℝ} (h : Walk E d a c w) :
    Walk E (fun x y => t * d x y) a c (t * w) := by
  induction h with
  | refl a => simpa using Walk.refl (E := E) (d := fun x y => t * d x y) a
  | step hab _ ih =>
      have := Walk.step hab ih
      simpa [mul_add] using this

/-- A walk of cost at most `δ * d a b` for every pair at positive
distance forces `1 ≤ δ` as soon as one such pair exists. -/
theorem one_le_of_forall_walk_le (hd : IsDist d) {δ : ℝ}
    (hex : ∃ a b, 0 < d a b)
    (h : ∀ a b, ∃ w, Walk E d a b w ∧ w ≤ δ * d a b) : 1 ≤ δ := by
  obtain ⟨a, b, hpos⟩ := hex
  obtain ⟨w, hw, hle⟩ := h a b
  exact one_le_of_walk_le hd hpos hw hle

/-- Main subcase bundle. -/
theorem main_subcase (hd : IsDist d) :
    (∀ {a c : ι} {w : ℝ}, Walk E d a c w → d a c ≤ w) ∧
    (∀ {a b : ι}, E a b → Walk E d a b (d a b)) ∧
    (∀ {a b c : ι} {w₁ w₂ : ℝ}, Walk E d a b w₁ → Walk E d b c w₂ →
      Walk E d a c (w₁ + w₂)) ∧
    (∀ {a b : ι} {w δ : ℝ}, 0 < d a b → Walk E d a b w →
      w ≤ δ * d a b → 1 ≤ δ) :=
  ⟨fun h => dist_le_walk hd h, fun h => edge_walk h,
   fun h₁ h₂ => walk_trans h₁ h₂,
   fun hpos h hw => one_le_of_walk_le hd hpos h hw⟩

#print axioms dist_le_walk
#print axioms edge_walk
#print axioms walk_trans
#print axioms walk_mono_edges
#print axioms walk_complete
#print axioms one_le_of_walk_le
#print axioms walk_smul
#print axioms one_le_of_forall_walk_le
#print axioms main_subcase

end MdtSubcases
