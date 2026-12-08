import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Left to Solve mo-221066 — edit distance vs. canonical
adjacency matrix distance

Problem page: https://lefttosolve.com/p/mo-221066
Source question: https://mathoverflow.net/questions/221066
Exact formal statement verified 2026-12-08 from
`statements/mo-221066.lean` in `lefttosolve2/open-math-agents`
(statement blob `56cf84df1ccee0f5ab104abc94996120fef9b1d3`).
The definitions below replicate that statement file exactly.

For a canonical labelling `C` (each `C G` is a relabelling of
`G`, and `C` is invariant under relabelling the input), the
expected gap between the canonical adjacency matrix distance
and the isomorphism-invariant edit distance is nonnegative and
equals twice the expected improvement in edge overlap achieved
by optimal relabelling over the canonical alignment.  This is
the pointwise identity
`matrixDistance - editDistance
  = 2 * (bestOverlap - overlap (C G) (C H))`,
averaged over the law.  For `n ≥ 4` there is no
distribution-independent value, even for independent draws
from a common law: a point mass at the empty graph gives gap
`0`, while some two-point law gives positive gap.  For the
latter, among the five template graphs consisting of a single
edge, a triangle, a star `K₁,₃`, a matching of two edges and a
pendant triangle (all on four vertices), some pair must have
canonical overlap strictly below the best overlap, for every
canonical labelling: otherwise the single-edge representative
edge lies in every representative, the triangle, star and
matching representatives are all contained in the pendant
triangle representative, and counting the one extra edge of
the latter gives a contradiction.

Status note (2026-12-08): duplicate-disclosed.  Checking
before proof work found `proofs/mo-221066.lean` already on
upstream `lefttosolve2/open-math-agents` main (existence
checked by a HEAD request only; the brief's agent notes also
report a proof on main).  The upstream proof body was not
read or copied.  This is our own proof, a verified local
proof for the Musemath repository, not a claim to a new
upstream solution.  No fork or upstream pull request has been
opened from it.
-/

namespace Musemath.Mo221066

noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

open Classical in
def edges {n : ℕ} (G : Graph n) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset

def relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) : Graph n :=
  G.map p.toEmbedding

def IsCanonical {n : ℕ} (C : Graph n → Graph n) : Prop :=
  (∀ G, ∃ p, C G = relabel p G) ∧ ∀ G p, C (relabel p G) = C G

def edgeDifference {n : ℕ} (G H : Graph n) : ℕ :=
  ((edges G \ edges H) ∪ (edges H \ edges G)).card

def matrixDistance {n : ℕ} (C : Graph n → Graph n) (G H : Graph n) : ℕ :=
  edgeDifference (C G) (C H)

def editDistance {n : ℕ} (G H : Graph n) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      edgeDifference (relabel p.1 G) (relabel p.2 H))

def overlap {n : ℕ} (G H : Graph n) : ℕ :=
  (edges G ∩ edges H).card

def bestOverlap {n : ℕ} (G H : Graph n) : ℕ :=
  Finset.univ.sup (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    overlap (relabel p.1 G) (relabel p.2 H))

def expectedGap {n : ℕ} (C : Graph n → Graph n)
    (law : PMF (Graph n × Graph n)) : ℝ :=
  ∑ pair, (law pair).toReal *
    ((matrixDistance C pair.1 pair.2 : ℝ) - (editDistance pair.1 pair.2 : ℝ))

def iidLaw {n : ℕ} (law : PMF (Graph n)) : PMF (Graph n × Graph n) :=
  law.bind (fun G => law.map (Prod.mk G))

/-! ## General lemmas -/

private lemma sym2_map_perm_injective {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Function.Injective (Sym2.map p) := by
  apply Function.LeftInverse.injective (g := Sym2.map p.symm)
  intro e
  induction e using Sym2.inductionOn with
  | _ a b => simp [Sym2.map_mk]

private lemma edges_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    edges (relabel p G) = (edges G).image (Sym2.map p) := by
  classical
  ext e
  constructor
  · intro he
    have he' : e ∈ (relabel p G).edgeSet := SimpleGraph.mem_edgeFinset.mp he
    rw [relabel, SimpleGraph.edgeSet_map] at he'
    obtain ⟨a, ha, rfl⟩ := he'
    exact Finset.mem_image.mpr
      ⟨a, SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    apply SimpleGraph.mem_edgeFinset.mpr
    rw [relabel, SimpleGraph.edgeSet_map]
    exact ⟨a, SimpleGraph.mem_edgeFinset.mp ha, rfl⟩

private lemma card_edges_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    (edges (relabel p G)).card = (edges G).card := by
  rw [edges_relabel, Finset.card_image_of_injective _ (sym2_map_perm_injective p)]

private lemma edges_relabel_one {n : ℕ} (G : Graph n) :
    edges (relabel 1 G) = edges G := by
  rw [edges_relabel]
  simp

private lemma relabel_bot {n : ℕ} (p : Equiv.Perm (Fin n)) :
    relabel p (⊥ : Graph n) = ⊥ := by
  ext x y
  simp [relabel, SimpleGraph.map_adj']

private lemma edgeDifference_int {n : ℕ} (G H : Graph n) :
    (edgeDifference G H : ℤ) =
      (edges G).card + (edges H).card - 2 * (overlap G H : ℤ) := by
  have h1 := Finset.card_sdiff_add_card_inter (edges G) (edges H)
  have h2 := Finset.card_sdiff_add_card_inter (edges H) (edges G)
  have hdisj : Disjoint (edges G \ edges H) (edges H \ edges G) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_sdiff] at he1 he2
    exact he1.2 he2.1
  have h3 : ((edges G \ edges H) ∪ (edges H \ edges G)).card =
      (edges G \ edges H).card + (edges H \ edges G).card :=
    Finset.card_union_of_disjoint hdisj
  have h4 : (edges H ∩ edges G).card = (edges G ∩ edges H).card := by
    rw [Finset.inter_comm]
  unfold edgeDifference overlap
  omega

private lemma overlap_le_best {n : ℕ} (G H : Graph n)
    (p q : Equiv.Perm (Fin n)) :
    overlap (relabel p G) (relabel q H) ≤ bestOverlap G H := by
  unfold bestOverlap
  show (fun r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      overlap (relabel r.1 G) (relabel r.2 H)) (p, q) ≤
    Finset.univ.sup (fun r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      overlap (relabel r.1 G) (relabel r.2 H))
  exact Finset.le_sup (s := Finset.univ)
    (f := fun r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      overlap (relabel r.1 G) (relabel r.2 H)) (b := (p, q))
    (Finset.mem_univ (p, q))

private lemma card_le_best_of_subset {n : ℕ} {G H : Graph n}
    (p : Equiv.Perm (Fin n))
    (hsub : edges (relabel p G) ⊆ edges H) :
    (edges G).card ≤ bestOverlap G H := by
  have hover : overlap (relabel p G) H = (edges G).card := by
    unfold overlap
    rw [Finset.inter_eq_left.mpr hsub, card_edges_relabel]
  have hle := overlap_le_best G H p 1
  rwa [show relabel (1 : Equiv.Perm (Fin n)) H = H from by
    ext x y; simp [relabel], hover] at hle

private lemma editDistance_int {n : ℕ} (G H : Graph n) :
    (editDistance G H : ℤ) =
      (edges G).card + (edges H).card - 2 * (bestOverlap G H : ℤ) := by
  obtain ⟨pmin, -, hpmin⟩ := Finset.exists_min_image Finset.univ
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      edgeDifference (relabel p.1 G) (relabel p.2 H)) Finset.univ_nonempty
  obtain ⟨pmax, -, hpmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      overlap (relabel p.1 G) (relabel p.2 H)) Finset.univ_nonempty
  have hedit : editDistance G H =
      edgeDifference (relabel pmin.1 G) (relabel pmin.2 H) :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ pmin))
      (Finset.le_inf' _ _ fun x _ => hpmin x (Finset.mem_univ x))
  have hbest : bestOverlap G H =
      overlap (relabel pmax.1 G) (relabel pmax.2 H) :=
    le_antisymm (Finset.sup_le fun x _ => hpmax x (Finset.mem_univ x))
      (by unfold bestOverlap; apply Finset.le_sup (b := pmax); exact Finset.mem_univ pmax)
  have hle1 : editDistance G H ≤
      edgeDifference (relabel pmax.1 G) (relabel pmax.2 H) :=
    Finset.inf'_le _ (Finset.mem_univ pmax)
  have hle2 : overlap (relabel pmin.1 G) (relabel pmin.2 H) ≤
      bestOverlap G H := by
    rw [hbest]
    exact hpmax pmin (Finset.mem_univ pmin)
  have hfmin := edgeDifference_int (relabel pmin.1 G) (relabel pmin.2 H)
  have hfmax := edgeDifference_int (relabel pmax.1 G) (relabel pmax.2 H)
  rw [card_edges_relabel, card_edges_relabel] at hfmin hfmax
  omega

private lemma card_edges_canonical {n : ℕ} {C : Graph n → Graph n}
    (hC : IsCanonical C) (G : Graph n) :
    (edges (C G)).card = (edges G).card := by
  obtain ⟨p, hp⟩ := hC.1 G
  rw [hp, card_edges_relabel]

/-- The pointwise gap identity, and optimality of the best
overlap over the canonical alignment. -/
private lemma pointwise_gap {n : ℕ} {C : Graph n → Graph n}
    (hC : IsCanonical C) (G H : Graph n) :
    (matrixDistance C G H : ℝ) - (editDistance G H : ℝ) =
        2 * ((bestOverlap G H : ℝ) - (overlap (C G) (C H) : ℝ)) ∧
      overlap (C G) (C H) ≤ bestOverlap G H := by
  obtain ⟨p, hp⟩ := hC.1 G
  obtain ⟨q, hq⟩ := hC.1 H
  have hmatrix : (matrixDistance C G H : ℤ) =
      (edges G).card + (edges H).card - 2 * (overlap (C G) (C H) : ℤ) := by
    unfold matrixDistance
    have h := edgeDifference_int (C G) (C H)
    rwa [card_edges_canonical hC, card_edges_canonical hC] at h
  have hedge := editDistance_int G H
  constructor
  · have h1 : (matrixDistance C G H : ℝ) =
        (edges G).card + (edges H).card - 2 * (overlap (C G) (C H) : ℝ) := by
      exact_mod_cast hmatrix
    have h2 : (editDistance G H : ℝ) =
        (edges G).card + (edges H).card - 2 * (bestOverlap G H : ℝ) := by
      exact_mod_cast hedge
    linarith
  · rw [hp, hq]
    exact overlap_le_best G H p q

private lemma expectedGap_eq {n : ℕ} {C : Graph n → Graph n}
    (hC : IsCanonical C) (law : PMF (Graph n × Graph n)) :
    0 ≤ expectedGap C law ∧
      expectedGap C law = 2 * ∑ pair, (law pair).toReal *
        ((bestOverlap pair.1 pair.2 : ℝ) -
          (overlap (C pair.1) (C pair.2) : ℝ)) := by
  have hterm : ∀ pair : Graph n × Graph n,
      (law pair).toReal *
          ((matrixDistance C pair.1 pair.2 : ℝ) -
            (editDistance pair.1 pair.2 : ℝ)) =
        2 * ((law pair).toReal *
          ((bestOverlap pair.1 pair.2 : ℝ) -
            (overlap (C pair.1) (C pair.2) : ℝ))) := by
    intro pair
    rw [(pointwise_gap hC pair.1 pair.2).1]
    ring
  have heq : expectedGap C law =
      2 * ∑ pair, (law pair).toReal *
        ((bestOverlap pair.1 pair.2 : ℝ) -
          (overlap (C pair.1) (C pair.2) : ℝ)) := by
    unfold expectedGap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun pair _ => hterm pair
  refine ⟨?_, heq⟩
  rw [heq]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro pair _
  apply mul_nonneg ENNReal.toReal_nonneg
  have hle := (pointwise_gap hC pair.1 pair.2).2
  have : (overlap (C pair.1) (C pair.2) : ℝ) ≤ (bestOverlap pair.1 pair.2 : ℝ) := by
    exact_mod_cast hle
  linarith

/-! ## Template graphs on four vertices -/

private def v0 {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨0, by omega⟩
private def v1 {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨1, by omega⟩
private def v2 {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨2, by omega⟩
private def v3 {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨3, by omega⟩

private lemma v0_ne_v1 {n : ℕ} (hn : 4 ≤ n) : v0 hn ≠ v1 hn := by simp [v0, v1]
private lemma v0_ne_v2 {n : ℕ} (hn : 4 ≤ n) : v0 hn ≠ v2 hn := by simp [v0, v2]
private lemma v0_ne_v3 {n : ℕ} (hn : 4 ≤ n) : v0 hn ≠ v3 hn := by simp [v0, v3]
private lemma v1_ne_v2 {n : ℕ} (hn : 4 ≤ n) : v1 hn ≠ v2 hn := by simp [v1, v2]
private lemma v1_ne_v3 {n : ℕ} (hn : 4 ≤ n) : v1 hn ≠ v3 hn := by simp [v1, v3]
private lemma v2_ne_v3 {n : ℕ} (hn : 4 ≤ n) : v2 hn ≠ v3 hn := by simp [v2, v3]

private def graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : Graph n :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

private lemma edges_graphOf {n : ℕ} {s : Finset (Sym2 (Fin n))}
    (hs : ∀ e ∈ s, ¬ e.IsDiag) : edges (graphOf s) = s := by
  classical
  ext e
  constructor
  · intro he
    have he' : e ∈ (graphOf s).edgeSet := SimpleGraph.mem_edgeFinset.mp he
    rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  · intro he
    apply SimpleGraph.mem_edgeFinset.mpr
    rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he, by simpa [Sym2.mem_diagSet] using hs e he⟩

private def singleGraph {n : ℕ} (hn : 4 ≤ n) : Graph n :=
  graphOf {s(v0 hn, v1 hn)}

private def triangleGraph {n : ℕ} (hn : 4 ≤ n) : Graph n :=
  graphOf {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v1 hn, v2 hn)}

private def starGraph {n : ℕ} (hn : 4 ≤ n) : Graph n :=
  graphOf {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v0 hn, v3 hn)}

private def matchingGraph {n : ℕ} (hn : 4 ≤ n) : Graph n :=
  graphOf {s(v0 hn, v1 hn), s(v2 hn, v3 hn)}

private def pendantGraph {n : ℕ} (hn : 4 ≤ n) : Graph n :=
  graphOf {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v1 hn, v2 hn), s(v0 hn, v3 hn)}

private lemma edges_single {n : ℕ} (hn : 4 ≤ n) :
    edges (singleGraph hn) = {s(v0 hn, v1 hn)} := by
  apply edges_graphOf
  intro e he
  simp only [Finset.mem_singleton] at he
  rw [he, Sym2.mk_isDiag_iff]
  exact v0_ne_v1 hn

private lemma edges_triangle {n : ℕ} (hn : 4 ≤ n) :
    edges (triangleGraph hn) =
      {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v1 hn, v2 hn)} := by
  apply edges_graphOf
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
  · exact v0_ne_v1 hn
  · exact v0_ne_v2 hn
  · exact v1_ne_v2 hn

private lemma edges_star {n : ℕ} (hn : 4 ≤ n) :
    edges (starGraph hn) =
      {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v0 hn, v3 hn)} := by
  apply edges_graphOf
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
  · exact v0_ne_v1 hn
  · exact v0_ne_v2 hn
  · exact v0_ne_v3 hn

private lemma edges_matching {n : ℕ} (hn : 4 ≤ n) :
    edges (matchingGraph hn) = {s(v0 hn, v1 hn), s(v2 hn, v3 hn)} := by
  apply edges_graphOf
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
  · exact v0_ne_v1 hn
  · exact v2_ne_v3 hn

private lemma edges_pendant {n : ℕ} (hn : 4 ≤ n) :
    edges (pendantGraph hn) =
      {s(v0 hn, v1 hn), s(v0 hn, v2 hn), s(v1 hn, v2 hn), s(v0 hn, v3 hn)} := by
  apply edges_graphOf
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
  · exact v0_ne_v1 hn
  · exact v0_ne_v2 hn
  · exact v1_ne_v2 hn
  · exact v0_ne_v3 hn

private lemma card_edges_single {n : ℕ} (hn : 4 ≤ n) :
    (edges (singleGraph hn)).card = 1 := by
  rw [edges_single, Finset.card_singleton]

private lemma card_edges_triangle {n : ℕ} (hn : 4 ≤ n) :
    (edges (triangleGraph hn)).card = 3 := by
  rw [edges_triangle, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [v0, v1, v2]
  · simp [v0, v1, v2]

private lemma card_edges_star {n : ℕ} (hn : 4 ≤ n) :
    (edges (starGraph hn)).card = 3 := by
  rw [edges_star, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [v0, v2, v3]
  · simp [v0, v1, v2, v3]

private lemma card_edges_matching {n : ℕ} (hn : 4 ≤ n) :
    (edges (matchingGraph hn)).card = 2 := by
  rw [edges_matching, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp [v0, v1, v2, v3]

private lemma card_edges_pendant {n : ℕ} (hn : 4 ≤ n) :
    (edges (pendantGraph hn)).card = 4 := by
  rw [edges_pendant, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [v0, v1, v2, v3]
  · simp [v0, v1, v2, v3]
  · simp [v0, v1, v2, v3]

/-! ## Structural forms of representatives -/

private lemma triangle_form {α : Type*} [DecidableEq α] {a b c0 c1 c2 : α}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hmem : s(a, b) ∈ ({s(c0, c1), s(c0, c2), s(c1, c2)} : Finset (Sym2 α))) :
    ∃ x, x ≠ a ∧ x ≠ b ∧
      ({s(c0, c1), s(c0, c2), s(c1, c2)} : Finset (Sym2 α)) =
        {s(a, b), s(a, x), s(b, x)} := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨c2, h02.symm, h12.symm, by ext e; aesop⟩
  · exact ⟨c2, h12.symm, h02.symm, by ext e; aesop⟩
  · exact ⟨c1, h01.symm, h12, by ext e; aesop⟩
  · exact ⟨c1, h12, h01.symm, by ext e; aesop⟩
  · exact ⟨c0, h01, h02, by ext e; aesop⟩
  · exact ⟨c0, h02, h01, by ext e; aesop⟩

private lemma star_form {α : Type*} [DecidableEq α] {a b c0 c1 c2 c3 : α}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hmem : s(a, b) ∈
      ({s(c0, c1), s(c0, c2), s(c0, c3)} : Finset (Sym2 α))) :
    ∃ s0 y z, y ≠ z ∧
      ((s0 = a ∧ y ≠ b ∧ z ≠ b) ∨ (s0 = b ∧ y ≠ a ∧ z ≠ a)) ∧
      ({s(c0, c1), s(c0, c2), s(c0, c3)} : Finset (Sym2 α)) =
        {s(a, b), s(s0, y), s(s0, z)} := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨a, c2, c3, h23, Or.inl ⟨rfl, h12.symm, h13.symm⟩, by ext e; aesop⟩
  · exact ⟨b, c2, c3, h23, Or.inr ⟨rfl, h12.symm, h13.symm⟩, by ext e; aesop⟩
  · exact ⟨a, c1, c3, h13, Or.inl ⟨rfl, h12, h23.symm⟩, by ext e; aesop⟩
  · exact ⟨b, c1, c3, h13, Or.inr ⟨rfl, h12, h23.symm⟩, by ext e; aesop⟩
  · exact ⟨a, c1, c2, h12, Or.inl ⟨rfl, h13, h23⟩, by ext e; aesop⟩
  · exact ⟨b, c1, c2, h12, Or.inr ⟨rfl, h13, h23⟩, by ext e; aesop⟩

private lemma matching_form {α : Type*} [DecidableEq α] {a b c0 c1 c2 c3 : α}
    (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3)
    (h23 : c2 ≠ c3) (h01 : c0 ≠ c1)
    (hmem : s(a, b) ∈ ({s(c0, c1), s(c2, c3)} : Finset (Sym2 α))) :
    ∃ u v, u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧
      ({s(c0, c1), s(c2, c3)} : Finset (Sym2 α)) = {s(a, b), s(u, v)} := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨c2, c3, h02.symm, h12.symm, h03.symm, h13.symm, by ext e; aesop⟩
  · exact ⟨c2, c3, h12.symm, h02.symm, h13.symm, h03.symm, by ext e; aesop⟩
  · exact ⟨c0, c1, h02, h03, h12, h13, by ext e; aesop⟩
  · exact ⟨c0, c1, h03, h02, h13, h12, by ext e; aesop⟩

private lemma tri_edge {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (hxa : x ≠ a) (hyb : y ≠ b)
    (hmem : s(a, y) ∈ ({s(a, b), s(a, x), s(b, x)} : Finset (Sym2 α))) :
    y = x := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  rcases hmem with (⟨-, rfl⟩ | ⟨h1, -⟩) | (⟨-, rfl⟩ | ⟨h1, -⟩) |
    (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact absurd rfl hyb
  · exact absurd h1 hab
  · rfl
  · exact absurd h1 hxa.symm
  · exact absurd h1 hab
  · exact absurd h1 hxa.symm

private lemma tri_edge' {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (hxb : x ≠ b) (hya : y ≠ a)
    (hmem : s(b, y) ∈ ({s(a, b), s(a, x), s(b, x)} : Finset (Sym2 α))) :
    y = x := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  rcases hmem with (⟨h1, -⟩ | ⟨-, rfl⟩) | (⟨h1, -⟩ | ⟨h1, -⟩) |
    (⟨-, rfl⟩ | ⟨h1, -⟩)
  · exact absurd h1 hab.symm
  · exact absurd rfl hya
  · exact absurd h1 hab.symm
  · exact absurd h1 hxb.symm
  · rfl
  · exact absurd h1 hxb.symm

private lemma subset_of_overlap_ge {n : ℕ} {A B : Graph n} {k : ℕ}
    (hcard : (edges A).card = k) (hover : k ≤ overlap A B) :
    edges A ⊆ edges B := by
  have hinter : edges A ∩ edges B = edges A := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    unfold overlap at hover
    omega
  intro e he
  have : e ∈ edges A ∩ edges B := by rw [hinter]; exact he
  exact (Finset.mem_inter.mp this).2

/-- Among the five template graphs, some pair has canonical
overlap strictly below the best overlap, for every canonical
labelling. -/
private lemma exists_positive_pair {n : ℕ} (hn : 4 ≤ n)
    {C : Graph n → Graph n} (hC : IsCanonical C) :
    ∃ A B : Graph n, A ≠ B ∧ overlap (C A) (C B) < bestOverlap A B := by
  by_contra hcon
  push Not at hcon
  -- Template edge counts, hence pairwise distinctness where needed.
  have hcard1 : (edges (C (singleGraph hn))).card = 1 := by
    rw [card_edges_canonical hC, card_edges_single]
  have hcardT : (edges (C (triangleGraph hn))).card = 3 := by
    rw [card_edges_canonical hC, card_edges_triangle]
  have hcardS : (edges (C (starGraph hn))).card = 3 := by
    rw [card_edges_canonical hC, card_edges_star]
  have hcardM : (edges (C (matchingGraph hn))).card = 2 := by
    rw [card_edges_canonical hC, card_edges_matching]
  have hcardP : (edges (C (pendantGraph hn))).card = 4 := by
    rw [card_edges_canonical hC, card_edges_pendant]
  have hne : ∀ {A B : Graph n}, (edges A).card ≠ (edges B).card → A ≠ B :=
    fun h hAB => h (by rw [hAB])
  -- Best-overlap lower bounds from the aligned templates.
  have hsub_single : ∀ X : Graph n, s(v0 hn, v1 hn) ∈ edges X →
      1 ≤ bestOverlap (singleGraph hn) X := by
    intro X hX
    have h := card_le_best_of_subset (G := singleGraph hn) (H := X) 1 (by
      rw [edges_relabel_one, edges_single]
      exact Finset.singleton_subset_iff.mpr hX)
    rwa [card_edges_single] at h
  have hbest1T : 1 ≤ bestOverlap (singleGraph hn) (triangleGraph hn) :=
    hsub_single _ (by rw [edges_triangle]; simp)
  have hbest1S : 1 ≤ bestOverlap (singleGraph hn) (starGraph hn) :=
    hsub_single _ (by rw [edges_star]; simp)
  have hbest1M : 1 ≤ bestOverlap (singleGraph hn) (matchingGraph hn) :=
    hsub_single _ (by rw [edges_matching]; simp)
  have hbestTP : 3 ≤ bestOverlap (triangleGraph hn) (pendantGraph hn) := by
    have h := card_le_best_of_subset (G := triangleGraph hn)
      (H := pendantGraph hn) 1 (by
        rw [edges_relabel_one, edges_triangle, edges_pendant]
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
        tauto)
    rwa [card_edges_triangle] at h
  have hbestSP : 3 ≤ bestOverlap (starGraph hn) (pendantGraph hn) := by
    have h := card_le_best_of_subset (G := starGraph hn)
      (H := pendantGraph hn) 1 (by
        rw [edges_relabel_one, edges_star, edges_pendant]
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
        tauto)
    rwa [card_edges_star] at h
  have hbestMP : 2 ≤ bestOverlap (matchingGraph hn) (pendantGraph hn) := by
    have h := card_le_best_of_subset (G := matchingGraph hn)
      (H := pendantGraph hn) (Equiv.swap (v0 hn) (v2 hn)) (by
        rw [edges_relabel, edges_matching, edges_pendant]
        intro e he
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with ⟨e', rfl | rfl, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Or.inr rfl)))
    rwa [card_edges_matching] at h
  -- Canonical overlaps are therefore at least the thresholds.
  have hover1T : 1 ≤ overlap (C (singleGraph hn)) (C (triangleGraph hn)) :=
    le_trans hbest1T (hcon _ _ (hne (by
      rw [card_edges_single, card_edges_triangle]; norm_num)))
  have hover1S : 1 ≤ overlap (C (singleGraph hn)) (C (starGraph hn)) :=
    le_trans hbest1S (hcon _ _ (hne (by
      rw [card_edges_single, card_edges_star]; norm_num)))
  have hover1M : 1 ≤ overlap (C (singleGraph hn)) (C (matchingGraph hn)) :=
    le_trans hbest1M (hcon _ _ (hne (by
      rw [card_edges_single, card_edges_matching]; norm_num)))
  have hsubT : edges (C (triangleGraph hn)) ⊆ edges (C (pendantGraph hn)) :=
    subset_of_overlap_ge hcardT (le_trans hbestTP (hcon _ _ (hne (by
      rw [card_edges_triangle, card_edges_pendant]; norm_num))))
  have hsubS : edges (C (starGraph hn)) ⊆ edges (C (pendantGraph hn)) :=
    subset_of_overlap_ge hcardS (le_trans hbestSP (hcon _ _ (hne (by
      rw [card_edges_star, card_edges_pendant]; norm_num))))
  have hsubM : edges (C (matchingGraph hn)) ⊆ edges (C (pendantGraph hn)) :=
    subset_of_overlap_ge hcardM (le_trans hbestMP (hcon _ _ (hne (by
      rw [card_edges_matching, card_edges_pendant]; norm_num))))
  -- Representative edge sets.
  obtain ⟨p1, hp1⟩ := hC.1 (singleGraph hn)
  obtain ⟨pT, hpT⟩ := hC.1 (triangleGraph hn)
  obtain ⟨pS, hpS⟩ := hC.1 (starGraph hn)
  obtain ⟨pM, hpM⟩ := hC.1 (matchingGraph hn)
  have hrep1 : edges (C (singleGraph hn)) = {s(p1 (v0 hn), p1 (v1 hn))} := by
    rw [hp1, edges_relabel, edges_single]
    simp [Sym2.map_mk]
  have hrepT : edges (C (triangleGraph hn)) =
      {s(pT (v0 hn), pT (v1 hn)), s(pT (v0 hn), pT (v2 hn)),
        s(pT (v1 hn), pT (v2 hn))} := by
    rw [hpT, edges_relabel, edges_triangle]
    simp [Sym2.map_mk]
  have hrepS : edges (C (starGraph hn)) =
      {s(pS (v0 hn), pS (v1 hn)), s(pS (v0 hn), pS (v2 hn)),
        s(pS (v0 hn), pS (v3 hn))} := by
    rw [hpS, edges_relabel, edges_star]
    simp [Sym2.map_mk]
  have hrepM : edges (C (matchingGraph hn)) =
      {s(pM (v0 hn), pM (v1 hn)), s(pM (v2 hn), pM (v3 hn))} := by
    rw [hpM, edges_relabel, edges_matching]
    simp [Sym2.map_mk]
  set a := p1 (v0 hn) with ha
  set b := p1 (v1 hn) with hb
  have hab : a ≠ b :=
    fun h => v0_ne_v1 hn (p1.injective h)
  have hmem_of_overlap : ∀ X : Graph n,
      1 ≤ overlap (C (singleGraph hn)) (C X) → s(a, b) ∈ edges (C X) := by
    intro X hover
    by_contra hnot
    have : overlap (C (singleGraph hn)) (C X) = 0 := by
      unfold overlap
      rw [hrep1]
      have hempty : {s(a, b)} ∩ edges (C X) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        have he1 : e = s(a, b) :=
          Finset.mem_singleton.mp (Finset.mem_inter.mp he).1
        exact hnot (he1 ▸ (Finset.mem_inter.mp he).2)
      rw [hempty]
      rfl
    omega
  have hmemT : s(a, b) ∈ edges (C (triangleGraph hn)) :=
    hmem_of_overlap _ hover1T
  have hmemS : s(a, b) ∈ edges (C (starGraph hn)) :=
    hmem_of_overlap _ hover1S
  have hmemM : s(a, b) ∈ edges (C (matchingGraph hn)) :=
    hmem_of_overlap _ hover1M
  -- Structural forms.
  obtain ⟨x, hxa, hxb, hTform⟩ := triangle_form
    (fun h => v0_ne_v1 hn (pT.injective h))
    (fun h => v0_ne_v2 hn (pT.injective h))
    (fun h => v1_ne_v2 hn (pT.injective h))
    (by rwa [hrepT] at hmemT)
  obtain ⟨s0, y, z, hyz, hs0, hSform⟩ := star_form
    (fun h => v0_ne_v1 hn (pS.injective h))
    (fun h => v0_ne_v2 hn (pS.injective h))
    (fun h => v0_ne_v3 hn (pS.injective h))
    (fun h => v1_ne_v2 hn (pS.injective h))
    (fun h => v1_ne_v3 hn (pS.injective h))
    (fun h => v2_ne_v3 hn (pS.injective h))
    (by rwa [hrepS] at hmemS)
  obtain ⟨u, v, hua, hub, hva, hvb, hMform⟩ := matching_form
    (fun h => v0_ne_v2 hn (pM.injective h))
    (fun h => v0_ne_v3 hn (pM.injective h))
    (fun h => v1_ne_v2 hn (pM.injective h))
    (fun h => v1_ne_v3 hn (pM.injective h))
    (fun h => v2_ne_v3 hn (pM.injective h))
    (fun h => v0_ne_v1 hn (pM.injective h))
    (by rwa [hrepM] at hmemM)
  have hT : edges (C (triangleGraph hn)) = {s(a, b), s(a, x), s(b, x)} := by
    rw [hrepT]; exact hTform
  have hS : edges (C (starGraph hn)) = {s(a, b), s(s0, y), s(s0, z)} := by
    rw [hrepS]; exact hSform
  have hM : edges (C (matchingGraph hn)) = {s(a, b), s(u, v)} := by
    rw [hrepM]; exact hMform
  -- The pendant representative is the triangle representative
  -- plus one extra edge.
  obtain ⟨extra, hextra_not, hextra_eq⟩ :
      ∃ extra, extra ∉ edges (C (triangleGraph hn)) ∧
        edges (C (pendantGraph hn)) =
          insert extra (edges (C (triangleGraph hn))) := by
    have hsdiff : (edges (C (pendantGraph hn)) \
        edges (C (triangleGraph hn))).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsubT, hcardP, hcardT]
    obtain ⟨extra, hextra⟩ := Finset.card_eq_one.mp hsdiff
    have hextra_mem : extra ∈ edges (C (pendantGraph hn)) \
        edges (C (triangleGraph hn)) := by
      rw [hextra]; exact Finset.mem_singleton_self extra
    refine ⟨extra, (Finset.mem_sdiff.mp hextra_mem).2, ?_⟩
    ext e
    constructor
    · intro he
      by_cases heT : e ∈ edges (C (triangleGraph hn))
      · exact Finset.mem_insert_of_mem heT
      · have : e ∈ edges (C (pendantGraph hn)) \
            edges (C (triangleGraph hn)) := Finset.mem_sdiff.mpr ⟨he, heT⟩
        rw [hextra] at this
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
    · intro he
      rcases Finset.mem_insert.mp he with rfl | heT
      · exact (Finset.mem_sdiff.mp hextra_mem).1
      · exact hsubT heT
  -- The matching's other edge must be the extra edge.
  have huvP : s(u, v) ∈ edges (C (pendantGraph hn)) :=
    hsubM (by rw [hM]; simp)
  have huv_notT : s(u, v) ∉ edges (C (triangleGraph hn)) := by
    rw [hT]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    rintro ((⟨h1, -⟩ | ⟨h1, -⟩) | (⟨h1, -⟩ | ⟨-, h2⟩) | (⟨h1, -⟩ | ⟨-, h2⟩))
    · exact hua h1
    · exact hub h1
    · exact hua h1
    · exact hva h2
    · exact hub h1
    · exact hvb h2
  have hextra_uv : extra = s(u, v) := by
    rw [hextra_eq] at huvP
    rcases Finset.mem_insert.mp huvP with h | h
    · exact h.symm
    · exact absurd h huv_notT
  -- The star's other edges lie in the pendant representative;
  -- at most one of them lies in the triangle representative,
  -- so one of them is the extra edge, which is therefore
  -- incident with `a` or `b` — contradicting `extra = s(u, v)`.
  have hyP : s(s0, y) ∈ edges (C (pendantGraph hn)) :=
    hsubS (by rw [hS]; simp)
  have hzP : s(s0, z) ∈ edges (C (pendantGraph hn)) :=
    hsubS (by rw [hS]; simp)
  rw [hextra_eq] at hyP hzP
  rcases hs0 with ⟨rfl, hyb, hzb⟩ | ⟨rfl, hya, hza⟩
  · rcases Finset.mem_insert.mp hyP with hy | hy
    · -- extra = s(a, y) = s(u, v), but u, v ≠ a
      rw [hextra_uv] at hy
      simp only [Sym2.eq_iff] at hy
      rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hua h1.symm
      · exact hva h1.symm
    · rcases Finset.mem_insert.mp hzP with hz | hz
      · rw [hextra_uv] at hz
        simp only [Sym2.eq_iff] at hz
        rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hua h1.symm
        · exact hva h1.symm
      · have hyx : y = x := tri_edge hab hxa hyb (by rwa [hT] at hy)
        have hzx : z = x := tri_edge hab hxa hzb (by rwa [hT] at hz)
        exact hyz (hyx.trans hzx.symm)
  · rcases Finset.mem_insert.mp hyP with hy | hy
    · rw [hextra_uv] at hy
      simp only [Sym2.eq_iff] at hy
      rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hub h1.symm
      · exact hvb h1.symm
    · rcases Finset.mem_insert.mp hzP with hz | hz
      · rw [hextra_uv] at hz
        simp only [Sym2.eq_iff] at hz
        rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hub h1.symm
        · exact hvb h1.symm
      · have hyx : y = x := tri_edge' hab hxb hya (by rwa [hT] at hy)
        have hzx : z = x := tri_edge' hab hxb hza (by rwa [hT] at hz)
        exact hyz (hyx.trans hzx.symm)

theorem main :
    ∀ (n : ℕ) (C : Graph n → Graph n), IsCanonical C →
      (∀ law : PMF (Graph n × Graph n),
        0 ≤ expectedGap C law ∧
        expectedGap C law = 2 * ∑ pair, (law pair).toReal *
          ((bestOverlap pair.1 pair.2 : ℝ) - (overlap (C pair.1) (C pair.2) : ℝ))) ∧
      (4 ≤ n → ∃ law₀ law₁ : PMF (Graph n),
        expectedGap C (iidLaw law₀) = 0 ∧ 0 < expectedGap C (iidLaw law₁)) := by
  intro n C hC
  refine ⟨fun law => expectedGap_eq hC law, ?_⟩
  intro hn
  obtain ⟨A, B, hAB, hgap⟩ := exists_positive_pair hn hC
  -- `law₀`: point mass at the empty graph.
  have hiid_pure : iidLaw (PMF.pure (⊥ : Graph n)) = PMF.pure (⊥, ⊥) := by
    unfold iidLaw
    simp [PMF.pure_bind, PMF.pure_map]
  have hgap_bot : expectedGap C (iidLaw (PMF.pure (⊥ : Graph n))) = 0 := by
    rw [hiid_pure]
    unfold expectedGap
    rw [Finset.sum_eq_single (⊥, ⊥)]
    · obtain ⟨p, hp⟩ := hC.1 (⊥ : Graph n)
      have hCbot : C (⊥ : Graph n) = ⊥ := by rw [hp, relabel_bot]
      have hmatrix : matrixDistance C (⊥ : Graph n) ⊥ = 0 := by
        unfold matrixDistance edgeDifference
        rw [hCbot]
        simp [edges]
      have hedge : editDistance (⊥ : Graph n) ⊥ = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        calc editDistance (⊥ : Graph n) ⊥
            ≤ edgeDifference (relabel 1 (⊥ : Graph n)) (relabel 1 ⊥) :=
              Finset.inf'_le _ (Finset.mem_univ (1, 1))
          _ = 0 := by
              rw [relabel_bot]
              unfold edgeDifference
              simp [edges]
      simp [hmatrix, hedge]
    · intro pair _ hpair
      rw [PMF.pure_apply_of_ne _ _ hpair]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ (⊥, ⊥)) hmem
  -- `law₁`: uniform on the positive-gap pair `{A, B}`.
  classical
  set law₁ : PMF (Graph n) := PMF.ofFinset
    (fun G => if G = A ∨ G = B then 1 / 2 else 0) {A, B}
    (by
      rw [Finset.sum_pair hAB]
      simp only [true_or, or_true, if_true]
      exact ENNReal.add_halves 1)
    (by
      intro G hG
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hG
      simp [hG.1, hG.2]) with hlaw₁
  have hmassA : law₁ A = 1 / 2 := by
    rw [hlaw₁, PMF.ofFinset_apply]
    simp
  have hmassB : law₁ B = 1 / 2 := by
    rw [hlaw₁, PMF.ofFinset_apply]
    simp [Ne.symm hAB]
  have hiid_mass : (1 / 2 : ENNReal) * (1 / 2) ≤ iidLaw law₁ (A, B) := by
    unfold iidLaw
    rw [PMF.bind_apply]
    refine le_trans ?_ (ENNReal.le_tsum A)
    rw [hmassA]
    gcongr
    rw [PMF.map_apply]
    refine le_trans ?_ (ENNReal.le_tsum B)
    simp [hmassB]
  have hiid_pos : 0 < (iidLaw law₁ (A, B)).toReal := by
    apply ENNReal.toReal_pos
    · intro hzero
      rw [hzero] at hiid_mass
      simp at hiid_mass
    · exact ne_top_of_le_ne_top (by simp) (PMF.coe_le_one _ _)
  have hgap_pos : 0 < expectedGap C (iidLaw law₁) := by
    rw [(expectedGap_eq hC (iidLaw law₁)).2]
    apply mul_pos (by norm_num)
    apply Finset.sum_pos'
    · intro pair _
      apply mul_nonneg ENNReal.toReal_nonneg
      have hle := (pointwise_gap hC pair.1 pair.2).2
      have : (overlap (C pair.1) (C pair.2) : ℝ) ≤
          (bestOverlap pair.1 pair.2 : ℝ) := by exact_mod_cast hle
      linarith
    · refine ⟨(A, B), Finset.mem_univ _, ?_⟩
      apply mul_pos hiid_pos
      have : (overlap (C A) (C B) : ℝ) < (bestOverlap A B : ℝ) := by
        exact_mod_cast hgap
      linarith
  exact ⟨PMF.pure ⊥, law₁, hgap_bot, hgap_pos⟩

end

end Musemath.Mo221066
