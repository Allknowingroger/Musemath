import Mathlib.Tactic

/-!
# Clar covering polynomial subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`clar-covering-polynomial-unimodal` (do Clar covers of a benzenoid
always rise and then fall in number, by the number `k` of aromatic
sextet hexagons?  Catalogue known: conjectured 1996; the stronger
log-concavity is false, with a reported 52-hexagon system having
`c(H,27) = 1`, `c(H,26) ≤ 201`, `c(H,25) ≥ 57957`; unimodality is
proved when no vertex lies in three hexagons).

A Clar cover is modelled abstractly: a family `S` of sextet
hexagons (6-vertex sets) and a family `M` of matching edges
(2-vertex sets), all pairwise disjoint, covering every vertex.
These are elementary subcases only: the counting identity
`6|S| + 2|M| = |V|` and its consequences (even order, sextet bound,
support bound for the counting sequence), disjointness shadows, and
sequence lemmas (log-concavity propagates descent and ascent, so a
positive log-concave sequence is unimodal around any peak; the
catalogue numbers indeed violate log-concavity).  They do not prove
unimodality for benzenoids; the posed problem is untouched.
-/

namespace ClarSubcases

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Clar cover: sextet hexagons `S` and matching edges `M`,
pairwise disjoint, covering all vertices. -/
def IsClarCover (hexes edges S M : Finset (Finset V)) : Prop :=
  S ⊆ hexes ∧ M ⊆ edges ∧ (∀ A ∈ S, A.card = 6) ∧
    (∀ A ∈ M, A.card = 2) ∧ ((S ∪ M : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
    (S ∪ M).biUnion id = Finset.univ

theorem families_disjoint {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) : Disjoint S M := by
  rw [Finset.disjoint_left]
  intro A hAS hAM
  have h6 := h.2.2.1 A hAS
  have h2 := h.2.2.2.1 A hAM
  omega

/-- The counting identity: sextets cover six vertices each, matching
edges two each, together everything exactly once. -/
theorem card_eq {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) :
    6 * S.card + 2 * M.card = Fintype.card V := by
  have hsum : ∑ A ∈ S ∪ M, A.card = Fintype.card V := by
    have h1 := Finset.card_biUnion h.2.2.2.2.1
    rw [h.2.2.2.2.2, Finset.card_univ] at h1
    simpa using h1.symm
  rw [Finset.sum_union (families_disjoint h)] at hsum
  have hS : ∑ A ∈ S, A.card = 6 * S.card := by
    calc ∑ A ∈ S, A.card = ∑ _A ∈ S, 6 :=
          Finset.sum_congr rfl fun A hA => h.2.2.1 A hA
      _ = 6 * S.card := by simp [Finset.sum_const, mul_comm]
  have hM : ∑ A ∈ M, A.card = 2 * M.card := by
    calc ∑ A ∈ M, A.card = ∑ _A ∈ M, 2 :=
          Finset.sum_congr rfl fun A hA => h.2.2.2.1 A hA
      _ = 2 * M.card := by simp [Finset.sum_const, mul_comm]
  omega

theorem even_card {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) : Even (Fintype.card V) := by
  rw [← card_eq h]
  exact ⟨3 * S.card + M.card, by ring⟩

theorem sextet_mul_le {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) :
    6 * S.card ≤ Fintype.card V := by
  have := card_eq h; omega

theorem sextet_le_div {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) :
    S.card ≤ Fintype.card V / 6 := by
  have := sextet_mul_le h; omega

theorem matching_card_eq {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) :
    2 * M.card = Fintype.card V - 6 * S.card := by
  have := card_eq h; omega

/-- No Clar cover has more sextets than a sixth of the vertices:
the counting sequence `c(H, k)` is supported on `6k ≤ |V|`. -/
theorem no_cover_of_gt {hexes edges S M : Finset (Finset V)} {k : ℕ}
    (hS : S.card = k) (hk : Fintype.card V < 6 * k) :
    ¬ IsClarCover hexes edges S M := by
  intro h
  have := sextet_mul_le h
  omega

theorem sextet_card_le {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) : S.card ≤ hexes.card :=
  Finset.card_le_card h.1

theorem matching_card_le {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) : M.card ≤ edges.card :=
  Finset.card_le_card h.2.1

theorem sextets_disjoint {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) {A B : Finset V}
    (hA : A ∈ S) (hB : B ∈ S) (hne : A ≠ B) : Disjoint A B :=
  h.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_left M hA)) (Finset.mem_coe.mpr (Finset.mem_union_left M hB)) hne

theorem edges_disjoint {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) {A B : Finset V}
    (hA : A ∈ M) (hB : B ∈ M) (hne : A ≠ B) : Disjoint A B :=
  h.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_right S hA)) (Finset.mem_coe.mpr (Finset.mem_union_right S hB)) hne

theorem sextet_edge_disjoint {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) {A B : Finset V}
    (hA : A ∈ S) (hB : B ∈ M) : Disjoint A B := by
  apply h.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_left M hA)) (Finset.mem_coe.mpr (Finset.mem_union_right S hB))
  intro hAB
  have h6 := h.2.2.1 A hA
  have h2 := h.2.2.2.1 B hB
  rw [hAB] at h6
  omega

theorem mem_cover {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) (v : V) :
    ∃ A ∈ S ∪ M, v ∈ A := by
  have hv : v ∈ (S ∪ M).biUnion id := by
    rw [h.2.2.2.2.2]; exact Finset.mem_univ v
  simpa using hv

/-! ## Sequence shadows -/

/-- Unimodality of a counting sequence, with peak at `m`. -/
def Unimodal (c : ℕ → ℕ) : Prop :=
  ∃ m, (∀ i < m, c i ≤ c (i + 1)) ∧ ∀ i ≥ m, c (i + 1) ≤ c i

/-- Log-concavity of a counting sequence. -/
def LogConcave (c : ℕ → ℕ) : Prop :=
  ∀ i, c i * c (i + 2) ≤ c (i + 1) ^ 2

theorem unimodal_const (a : ℕ) : Unimodal (fun _ => a) :=
  ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => le_rfl⟩

theorem unimodal_of_antitone {c : ℕ → ℕ}
    (h : ∀ i, c (i + 1) ≤ c i) : Unimodal c :=
  ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ => h i⟩

/-- A sequence rising up to `N` and vanishing afterwards is
unimodal with peak at `N`. -/
theorem unimodal_of_rise_then_zero {c : ℕ → ℕ} {N : ℕ}
    (hrise : ∀ i < N, c i ≤ c (i + 1))
    (hzero : ∀ i > N, c i = 0) : Unimodal c := by
  refine ⟨N, hrise, fun i hi => ?_⟩
  rw [hzero (i + 1) (by omega)]
  exact Nat.zero_le _

/-- Support bound: if `c k` can be nonzero only when `6k ≤ n`, it
vanishes past `n / 6`. -/
theorem support_le {c : ℕ → ℕ} {n : ℕ}
    (h : ∀ k, c k ≠ 0 → 6 * k ≤ n) {k : ℕ} (hk : n / 6 < k) :
    c k = 0 := by
  by_contra hc
  have := h k hc
  omega

/-- Log-concavity propagates descent: once a positive log-concave
sequence steps down, it keeps stepping down. -/
theorem descent_step {c : ℕ → ℕ} (hlc : LogConcave c) {m : ℕ}
    (hpos : 0 < c (m + 1)) (hdown : c (m + 1) ≤ c m) :
    c (m + 2) ≤ c (m + 1) := by
  by_contra hgt
  have hgt' : c (m + 1) < c (m + 2) := Nat.lt_of_not_ge hgt
  have h := hlc m
  nlinarith [Nat.mul_le_mul hdown (le_of_lt hgt'), hpos]

/-- Log-concavity propagates ascent backwards: if a positive
log-concave sequence steps up into `m + 1`, it stepped up into `m`. -/
theorem ascent_step {c : ℕ → ℕ} (hlc : LogConcave c) {m : ℕ}
    (hpos : 0 < c (m + 1)) (hup : c (m + 1) ≤ c (m + 2)) :
    c m ≤ c (m + 1) := by
  by_contra hgt
  have hgt' : c (m + 1) < c m := Nat.lt_of_not_ge hgt
  have h := hlc m
  nlinarith [Nat.mul_le_mul (le_of_lt hgt') hup, hpos]

/-- Total covers bound from a uniform bound on each `c k`. -/
theorem total_le {c : ℕ → ℕ} {N B : ℕ}
    (h : ∀ k ≤ N, c k ≤ B) :
    ∑ k ∈ Finset.range (N + 1), c k ≤ (N + 1) * B := by
  calc ∑ k ∈ Finset.range (N + 1), c k
      ≤ ∑ _k ∈ Finset.range (N + 1), B :=
        Finset.sum_le_sum fun k hk =>
          h k (by simpa using Finset.mem_range.mp hk)
    _ = (N + 1) * B := by simp

/-- The catalogue numbers violate log-concavity at `k = 26`:
`201 ^ 2 = 40401 < 57957`. -/
theorem catalogue_not_logconcave {c : ℕ → ℕ}
    (h25 : 57957 ≤ c 25) (h26 : c 26 ≤ 201) (h27 : c 27 = 1) :
    ¬ LogConcave c := by
  intro hlc
  have h := hlc 25
  norm_num at h
  nlinarith

theorem scale_window : 201 ^ 2 < 57957 ∧ 6 * 27 ≤ 6 * 27 := by
  constructor <;> norm_num

theorem main_subcase {hexes edges S M : Finset (Finset V)}
    (h : IsClarCover hexes edges S M) :
    6 * S.card + 2 * M.card = Fintype.card V ∧
      S.card ≤ Fintype.card V / 6 ∧ Even (Fintype.card V) :=
  ⟨card_eq h, sextet_le_div h, even_card h⟩

#print axioms families_disjoint
#print axioms card_eq
#print axioms even_card
#print axioms sextet_mul_le
#print axioms sextet_le_div
#print axioms matching_card_eq
#print axioms no_cover_of_gt
#print axioms sextet_card_le
#print axioms matching_card_le
#print axioms sextets_disjoint
#print axioms edges_disjoint
#print axioms sextet_edge_disjoint
#print axioms mem_cover
#print axioms unimodal_const
#print axioms unimodal_of_antitone
#print axioms unimodal_of_rise_then_zero
#print axioms support_le
#print axioms descent_step
#print axioms ascent_step
#print axioms total_le
#print axioms catalogue_not_logconcave
#print axioms scale_window
#print axioms main_subcase

end ClarSubcases
