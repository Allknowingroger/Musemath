import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `e-disk-graph-clique`, under own
explicit definitions.  The posed question -- whether maximum
clique in disk graphs with arbitrary radii is polynomial or
NP-hard (catalogue known: an EPTAS, XP in the number of distinct
radii, polynomial for nearly-equal radii) -- is untouched.  What
is proved here is only the elementary calculus around it: a
common point makes a clique, cliques are monotone and a largest
one exists, pairwise disjoint disks allow only trivial cliques,
containment gives adjacency, translation and scaling preserve
cliques, a proper colouring bounds clique size, the degree of a
member bounds a clique through it, intervals (the one-dimensional
shadow) do have the Helly property, and the `n ^ (2k)` scale
arithmetic behind the distinct-radii XP bound.
-/

namespace DiskCliqueSubcases

open Finset

variable {n : ℕ}

/-- Points in the plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Two disks are adjacent when they are distinct and intersect
(touching allowed): centre distance at most the sum of radii. -/
def Adj (c : Fin n → Pt) (r : Fin n → ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ dist (c i) (c j) ≤ r i + r j

/-- A clique: every two distinct members intersect. -/
def IsClique (c : Fin n → Pt) (r : Fin n → ℝ)
    (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → dist (c i) (c j) ≤ r i + r j

theorem adj_symm (c : Fin n → Pt) (r : Fin n → ℝ) {i j : Fin n}
    (h : Adj c r i j) : Adj c r j i := by
  refine ⟨Ne.symm h.1, ?_⟩
  rw [dist_comm]
  linarith [h.2]

theorem clique_empty (c : Fin n → Pt) (r : Fin n → ℝ) :
    IsClique c r (∅ : Finset (Fin n)) := by
  intro i hi
  simp at hi

theorem clique_singleton (c : Fin n → Pt) (r : Fin n → ℝ)
    (i : Fin n) : IsClique c r {i} := by
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

theorem clique_mono (c : Fin n → Pt) (r : Fin n → ℝ)
    {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hT : IsClique c r T) : IsClique c r S :=
  fun i hi j hj hij => hT i (hST hi) j (hST hj) hij

/-- A common point of all disks in `S` makes `S` a clique. -/
theorem clique_of_common_point (c : Fin n → Pt) (r : Fin n → ℝ)
    (S : Finset (Fin n)) (x : Pt)
    (hx : ∀ i ∈ S, dist x (c i) ≤ r i) : IsClique c r S := by
  intro i hi j hj _
  calc dist (c i) (c j) ≤ dist (c i) x + dist x (c j) :=
        dist_triangle _ _ _
    _ ≤ r i + r j := by
        rw [dist_comm (c i) x]
        exact add_le_add (hx i hi) (hx j hj)

/-- In particular, centres within `R` of a point and radii at
least `R` give a clique. -/
theorem clique_of_centres_near (c : Fin n → Pt) (r : Fin n → ℝ)
    (S : Finset (Fin n)) (x : Pt) (R : ℝ)
    (hc : ∀ i ∈ S, dist x (c i) ≤ R)
    (hr : ∀ i ∈ S, R ≤ r i) : IsClique c r S :=
  clique_of_common_point c r S x
    (fun i hi => le_trans (hc i hi) (hr i hi))

/-- A largest clique exists: there are only finitely many
subsets. -/
theorem exists_max_clique (c : Fin n → Pt) (r : Fin n → ℝ) :
    ∃ S : Finset (Fin n), IsClique c r S ∧
      ∀ T : Finset (Fin n), IsClique c r T → T.card ≤ S.card := by
  classical
  let 𝒞 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S => IsClique c r S)
  have hne : 𝒞.Nonempty :=
    ⟨∅, by simp [𝒞, clique_empty c r]⟩
  obtain ⟨S, hS, hmax⟩ := 𝒞.exists_max_image Finset.card hne
  refine ⟨S, by simpa [𝒞] using hS, fun T hT => ?_⟩
  exact hmax T (by simp [𝒞, hT])

theorem clique_card_le (S : Finset (Fin n)) : S.card ≤ n := by
  calc S.card ≤ Finset.univ.card := Finset.card_le_univ S
    _ = n := by simp

/-- Pairwise disjoint disks allow only trivial cliques. -/
theorem card_le_one_of_pairwise_disjoint (c : Fin n → Pt)
    (r : Fin n → ℝ)
    (h : ∀ i j : Fin n, i ≠ j → r i + r j < dist (c i) (c j))
    (S : Finset (Fin n)) (hS : IsClique c r S) : S.card ≤ 1 := by
  by_contra hcard
  have hcard : 1 < S.card := Nat.lt_of_not_le hcard
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  exact absurd (hS i hi j hj hij) (not_le.mpr (h i j hij))

/-- If disk `i` contains the centre of disk `j` and radii are
nonnegative, the two are adjacent. -/
theorem adj_of_centre_mem (c : Fin n → Pt) (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (hrj : 0 ≤ r j)
    (h : dist (c i) (c j) ≤ r i) : Adj c r i j :=
  ⟨hij, by linarith⟩

/-- Containment of one disk in another gives adjacency. -/
theorem adj_of_contains (c : Fin n → Pt) (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (hrj : 0 ≤ r j)
    (h : dist (c i) (c j) + r j ≤ r i) : Adj c r i j :=
  ⟨hij, by linarith⟩

/-- Equal radii: adjacency is centre distance at most `2R`. -/
theorem adj_equal_radii (c : Fin n → Pt) (R : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    Adj c (fun _ => R) i j ↔ dist (c i) (c j) ≤ 2 * R := by
  constructor
  · intro h; linarith [h.2]
  · intro h; exact ⟨hij, by linarith⟩

/-- Translating every centre preserves cliques. -/
theorem clique_translate (c : Fin n → Pt) (r : Fin n → ℝ)
    (S : Finset (Fin n)) (v : Pt) :
    IsClique (fun i => c i + v) r S ↔ IsClique c r S := by
  have hdist : ∀ i j : Fin n,
      dist (c i + v) (c j + v) = dist (c i) (c j) := by
    intro i j
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  constructor <;> intro h i hi j hj hij
  · rw [← hdist i j]; exact h i hi j hj hij
  · rw [hdist i j]; exact h i hi j hj hij

/-- Scaling centres and radii by a nonnegative factor preserves
cliques. -/
theorem clique_smul (c : Fin n → Pt) (r : Fin n → ℝ)
    (S : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) (hS : IsClique c r S) :
    IsClique (fun i => t • c i) (fun i => t * r i) S := by
  intro i hi j hj hij
  have h := hS i hi j hj hij
  have hd : dist (t • c i) (t • c j) = t * dist (c i) (c j) := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hd]
  calc t * dist (c i) (c j) ≤ t * (r i + r j) :=
        mul_le_mul_of_nonneg_left h ht
    _ = t * r i + t * r j := by ring

/-- A proper colouring with `m` colours bounds every clique by
`m`: members of a clique all get distinct colours. -/
theorem card_le_of_colouring (c : Fin n → Pt) (r : Fin n → ℝ)
    {m : ℕ} (f : Fin n → Fin m)
    (hf : ∀ i j : Fin n, Adj c r i j → f i ≠ f j)
    (S : Finset (Fin n)) (hS : IsClique c r S) : S.card ≤ m := by
  calc S.card ≤ Finset.univ.card :=
        Finset.card_le_card_of_injOn f
          (fun i _ => Finset.mem_univ (f i))
          (by
            intro i hi j hj hfi
            by_contra hij
            exact hf i j ⟨hij, hS i hi j hj hij⟩ hfi)
    _ = m := by simp

/-- A clique through `i` has at most one more member than `i`
has neighbours. -/
theorem card_le_one_add_degree (c : Fin n → Pt) (r : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : IsClique c r S)
    {i : Fin n} [DecidablePred (Adj c r i)] (hi : i ∈ S) :
    S.card ≤ 1 + (Finset.univ.filter (fun j => Adj c r i j)).card := by
  classical
  have hsub : S \ {i} ⊆
      Finset.univ.filter (fun j => Adj c r i j) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ j,
      ⟨fun h => hj.2 h.symm, hS i hi j hj.1 (fun h => hj.2 h.symm)⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (S \ {i}).card = S.card - 1 :=
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi)
  have h3 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

/-- One-dimensional Helly shadow: pairwise intersecting
intervals `[a i, b i]` have a common point.  (This fails for
disks in the plane, which is part of the difficulty.) -/
theorem interval_helly {a b : Fin n → ℝ} (hn : 0 < n)
    (h : ∀ i j : Fin n, a i ≤ b j) :
    ∃ x : ℝ, ∀ i : Fin n, a i ≤ x ∧ x ≤ b i := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image a hne
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_min_image b hne
  refine ⟨a i₀, fun i => ⟨?_, ?_⟩⟩
  · exact hi₀ i (Finset.mem_univ i)
  · exact le_trans (h i₀ j₀) (hj₀ i (Finset.mem_univ i))

/-- Distinct-radii XP scale arithmetic: `n ^ (2k)` grows in
both arguments in the relevant range. -/
theorem scale_window {n k : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 * k) ≤ n ^ (2 * k) ∧
      n ^ (2 * k) ≤ n ^ (2 * (k + 1)) := by
  constructor
  · exact Nat.pow_le_pow_left hn _
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem main_subcase (c : Fin n → Pt) (r : Fin n → ℝ) :
    (∃ S : Finset (Fin n), IsClique c r S ∧
      ∀ T : Finset (Fin n), IsClique c r T → T.card ≤ S.card) ∧
    ∀ S : Finset (Fin n), S.card ≤ n :=
  ⟨exists_max_clique c r, clique_card_le⟩

#print axioms adj_symm
#print axioms clique_of_common_point
#print axioms clique_of_centres_near
#print axioms exists_max_clique
#print axioms clique_card_le
#print axioms card_le_one_of_pairwise_disjoint
#print axioms adj_of_centre_mem
#print axioms adj_of_contains
#print axioms adj_equal_radii
#print axioms clique_translate
#print axioms clique_smul
#print axioms card_le_of_colouring
#print axioms card_le_one_add_degree
#print axioms interval_helly
#print axioms scale_window
#print axioms main_subcase

end DiskCliqueSubcases
