import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# e-erdos-girth — non-progress subcases (entry 549)

Own explicit definitions.  The Erdős girth conjecture —
graphs of girth at least `2k + 1` with `Ω(n ^ (1 + 1/k))`
edges, equivalently the matching spanner lower bound — is
untouched; no extremal construction and no upper bound is
given here.  Catalogue known: true for `k = 1, 2, 3, 5`;
best general exponent `1 + 2 / (3k - 3 + ε)`.

Proved: in a triangle-free graph the neighbours of a vertex
form an independent set; in a `C4`-free graph two distinct
vertices have at most one common neighbour (the counting
input to the `O(n ^ (3/2))` bound); ordered adjacent pairs
are counted by the degree sum; some
vertex has degree at least the average and some vertex at
most the average; walks in a subgraph are walks in the
graph and walks concatenate, so spanner paths compose;
distance layers change by at most one across an edge and
partition a ball; the Moore-bound geometric sum identity;
the projective-plane incidence counts satisfy
`2 * m ^ 2 ≤ n ^ 3`, the girth-six extremal scale; and the
scale arithmetic `m ^ 2 ≤ n ^ 3 → m ≤ n ^ 2`.
`main_subcase` combines these.
-/

namespace GirthSubcases

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {adj : α → α → Prop} [DecidableRel adj]

/-- Neighbours of a vertex, as a finset. -/
def Neigh (adj : α → α → Prop) [DecidableRel adj] (v : α) :
    Finset α :=
  Finset.univ.filter (adj v)

/-- No (directed) triangle: an edge `a-b` and `b-c` exclude
the shortcut `a-c`. -/
def TriangleFree (adj : α → α → Prop) : Prop :=
  ∀ a b c : α, adj a b → adj b c → ¬ adj a c

/-- No 4-cycle through two distinct vertices: distinct
vertices have no two distinct common neighbours. -/
def C4Free (adj : α → α → Prop) : Prop :=
  ∀ a b x y : α, a ≠ b → x ≠ y →
    adj a x → adj b x → adj a y → adj b y → False

omit [DecidableEq α] in
theorem neigh_not_adj_of_triangleFree (h : TriangleFree adj)
    {v x y : α} (hx : x ∈ Neigh adj v) (hy : y ∈ Neigh adj v) :
    ¬ adj x y := by
  simp only [Neigh, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx hy
  intro hxy
  exact h v x y hx hxy hy

theorem card_common_le_one (h : C4Free adj) {a b : α}
    (hab : a ≠ b) :
    (Neigh adj a ∩ Neigh adj b).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_inter, Neigh, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx hy
  by_contra hxy
  exact h a b x y hab hxy hx.1 hx.2 hy.1 hy.2

omit [DecidableEq α] in
theorem card_ordered_pairs_eq_sum_degree :
    (Finset.univ.filter
      (fun p : α × α => adj p.1 p.2)).card =
      ∑ v : α, (Neigh adj v).card := by
  rw [Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  rw [Neigh, Finset.card_filter]

omit [DecidableEq α] in
theorem exists_degree_ge_average [Nonempty α] :
    ∃ v : α, Fintype.card α * (Neigh adj v).card ≥
      ∑ u : α, (Neigh adj u).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ u : α, Fintype.card α * (Neigh adj u).card <
      ∑ _u : α, ∑ w : α, (Neigh adj w).card :=
    Finset.sum_lt_sum (fun u _ => le_of_lt (hcon u))
      ⟨Classical.arbitrary α, Finset.mem_univ _, hcon _⟩
  rw [← Finset.mul_sum] at hsum
  simp [Finset.sum_const, Finset.card_univ] at hsum

omit [DecidableEq α] in
theorem exists_degree_le_average [Nonempty α] :
    ∃ v : α, Fintype.card α * (Neigh adj v).card ≤
      ∑ u : α, (Neigh adj u).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ _u : α, ∑ w : α, (Neigh adj w).card <
      ∑ u : α, Fintype.card α * (Neigh adj u).card :=
    Finset.sum_lt_sum (fun u _ => le_of_lt (hcon u))
      ⟨Classical.arbitrary α, Finset.mem_univ _, hcon _⟩
  rw [← Finset.mul_sum] at hsum
  simp [Finset.sum_const, Finset.card_univ] at hsum

/-- A walk is a list whose consecutive entries are adjacent. -/
def IsWalk (adj : α → α → Prop) (l : List α) : Prop :=
  l.IsChain adj

omit [DecidableEq α] [Fintype α] in
theorem walk_mono {adjH adjG : α → α → Prop}
    (h : ∀ a b : α, adjH a b → adjG a b) {l : List α}
    (hl : IsWalk adjH l) : IsWalk adjG l :=
  hl.imp h

omit [DecidableEq α] [Fintype α] [DecidableRel adj] in
theorem walk_append {l₁ l₂ : List α} (h₁ : IsWalk adj l₁)
    (h₂ : IsWalk adj l₂)
    (hmid : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, adj x y) :
    IsWalk adj (l₁ ++ l₂) :=
  List.IsChain.append h₁ h₂ hmid

omit [DecidableEq α] [Fintype α] in
theorem walk_length_append (l₁ l₂ : List α) :
    (l₁ ++ l₂).length = l₁.length + l₂.length :=
  List.length_append

omit [DecidableEq α] [Fintype α] [DecidableRel adj] in
theorem layer_adj_le {d : α → ℕ}
    (hd : ∀ a b : α, adj a b → d b ≤ d a + 1)
    {a b : α} (hab : adj a b) : d b ≤ d a + 1 :=
  hd a b hab

omit [DecidableEq α] [Fintype α] [DecidableRel adj] in
theorem layer_adj_both {d : α → ℕ}
    (hd : ∀ a b : α, adj a b → d b ≤ d a + 1)
    (hsymm : ∀ a b : α, adj a b → adj b a)
    {a b : α} (hab : adj a b) :
    d b ≤ d a + 1 ∧ d a ≤ d b + 1 :=
  ⟨hd a b hab, hd b a (hsymm a b hab)⟩

omit [DecidableEq α] in
theorem ball_card_eq_sum_layers (d : α → ℕ) (k : ℕ) :
    (Finset.univ.filter (fun v => d v ≤ k)).card =
      ∑ i ∈ Finset.range (k + 1),
        (Finset.univ.filter (fun v => d v = i)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := d) (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv; exact hv.2
    · intro hv
      refine ⟨?_, hv⟩
      rw [hv]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  · intro v hv
    exact Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hv).2)

theorem moore_geom_sum (r : ℤ) (k : ℕ) :
    (r - 1) * ∑ i ∈ Finset.range k, r ^ i = r ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem incidence_counts (q : ℕ) :
    2 * ((q + 1) * (q ^ 2 + q + 1)) ^ 2 ≤
      (2 * (q ^ 2 + q + 1)) ^ 3 := by
  nlinarith [sq_nonneg ((q : ℤ) - 1), Nat.zero_le q]

theorem le_sq_of_sq_le_cube {m n : ℕ} (hn : 1 ≤ n)
    (h : m ^ 2 ≤ n ^ 3) : m ≤ n ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h1 : (n ^ 2) ^ 2 < m ^ 2 :=
    Nat.pow_lt_pow_left hcon (by norm_num)
  have h2 : n ^ 3 ≤ (n ^ 2) ^ 2 := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right hn
    norm_num
  omega

theorem stretch_path_le {t len : ℕ} (h : len ≤ t) :
    len - 1 ≤ t - 1 := by omega

theorem girth_scale_arith {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : m ^ k ≤ n ^ (k + 1)) : m ≤ n ^ (k + 1) := by
  by_contra hcon
  push Not at hcon
  have h1 : (n ^ (k + 1)) ^ k < m ^ k :=
    Nat.pow_lt_pow_left hcon (by omega)
  have h2 : n ^ (k + 1) ≤ (n ^ (k + 1)) ^ k := by
    nth_rewrite 1 [← pow_one (n ^ (k + 1))]
    apply Nat.pow_le_pow_right
    · exact Nat.one_le_pow _ _ hn
    · exact hk
  omega

theorem main_subcase (hT : TriangleFree adj) (hC : C4Free adj)
    {a b v x y : α} (hab : a ≠ b)
    (hx : x ∈ Neigh adj v) (hy : y ∈ Neigh adj v) :
    ¬ adj x y ∧ (Neigh adj a ∩ Neigh adj b).card ≤ 1 :=
  ⟨neigh_not_adj_of_triangleFree hT hx hy,
    card_common_le_one hC hab⟩

#print axioms neigh_not_adj_of_triangleFree
#print axioms card_common_le_one
#print axioms card_ordered_pairs_eq_sum_degree
#print axioms exists_degree_ge_average
#print axioms exists_degree_le_average
#print axioms walk_mono
#print axioms walk_append
#print axioms layer_adj_both
#print axioms ball_card_eq_sum_layers
#print axioms moore_geom_sum
#print axioms incidence_counts
#print axioms le_sq_of_sq_le_cube
#print axioms girth_scale_arith
#print axioms main_subcase

end GirthSubcases
