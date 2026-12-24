import Mathlib.Tactic

/-!
# e-lions-grid — subcases (explicitly non-progress)

Stated problem: lions move on the vertices of the `n × n` grid
graph; initially every vertex is contaminated except those with
lions; each round every lion moves to an adjacent vertex (or
stays); a vertex without a lion becomes contaminated if adjacent
to a contaminated vertex.  `n` lions suffice; `⌊n/2⌋` do not.
Do `n - 1` lions suffice for large `n`?  Known:
`⌊n/2⌋ + 1 ≤ L(n) ≤ n`.

The upstream definitions were not in the extracted statement, so
this file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  The `n - 1` question
itself is untouched.

Genuine attempt (side probes, not formalised; see the evidence
README): exact breadth-first search over lion positions and
contaminated sets shows 2 lions clear the `3 × 3` grid (6 rounds),
3 lions clear the `4 × 4` grid (6 rounds), while 2 lions cannot
clear the `4 × 4` grid and 1 lion cannot clear the `2 × 2` or
`3 × 3` grid.  Heuristic best-first search found clearing
schedules with `n - 1` lions for `n = 5, 6, 7`.  No general
`n - 1` construction or lower bound was found.

Proved subcases, explicitly non-progress:
* one round of contamination never contaminates an occupied
  vertex, and the empty contaminated set stays empty;
* contamination persists at unoccupied vertices;
* the row sweep with `n` lions (one per column, moving down one
  row per round) clears the `n × n` grid: after round `t` every
  contaminated vertex lies in a row below row `t`, so the grid is
  clear after `n - 1` rounds.  This formalises the known upper
  bound `L(n) ≤ n` under the definitions below.
-/

namespace LionsCS

/-- Vertices of the `n × n` grid: `(row, column)`. -/
abbrev Vertex (n : ℕ) := Fin n × Fin n

/-- Grid adjacency (sharing a side). -/
def Adj {n : ℕ} (u v : Vertex n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

theorem adj_row_le {n : ℕ} {u v : Vertex n} (h : Adj u v) :
    v.1.val ≤ u.1.val + 1 ∧ u.1.val ≤ v.1.val + 1 := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · constructor <;> omega
  · rcases h2 with h2 | h2 <;> constructor <;> omega

instance {n : ℕ} (u v : Vertex n) : Decidable (Adj u v) := by
  unfold Adj; infer_instance

/-- One round: lions occupy `occ` (cleaning those vertices), then
contamination spreads from the remaining contaminated vertices to
their unoccupied neighbours. -/
def step {n : ℕ} (occ C : Finset (Vertex n)) : Finset (Vertex n) :=
  (C \ occ) ∪ Finset.univ.filter
    (fun v => v ∉ occ ∧ ∃ u ∈ C \ occ, Adj u v)

/-- Contaminated set after `t` rounds under the schedule `occ`,
starting with every unoccupied vertex contaminated. -/
def contam {n : ℕ} (occ : ℕ → Finset (Vertex n)) : ℕ → Finset (Vertex n)
  | 0 => Finset.univ \ occ 0
  | t + 1 => step (occ (t + 1)) (contam occ t)

theorem step_disjoint_occ {n : ℕ} (occ C : Finset (Vertex n)) :
    Disjoint (step occ C) occ := by
  rw [Finset.disjoint_left]
  intro v hv hvocc
  simp only [step, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and] at hv
  rcases hv with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h hvocc

theorem step_empty {n : ℕ} (occ : Finset (Vertex n)) :
    step occ ∅ = ∅ := by
  simp [step]

theorem sdiff_subset_step {n : ℕ} (occ C : Finset (Vertex n)) :
    C \ occ ⊆ step occ C :=
  Finset.subset_union_left

/-- The row-sweep schedule: at time `t` the lions occupy all of
row `t` (empty once `t ≥ n`). -/
def rowOcc (n : ℕ) (t : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter (fun v => v.1.val = t)

theorem mem_rowOcc {n t : ℕ} {v : Vertex n} :
    v ∈ rowOcc n t ↔ v.1.val = t := by
  simp [rowOcc]

/-- Row-sweep invariant: after round `t`, contamination lies
strictly below row `t`. -/
theorem contam_rowOcc_subset {n : ℕ} (t : ℕ) :
    contam (rowOcc n) t ⊆
      Finset.univ.filter (fun v : Vertex n => t < v.1.val) := by
  induction t with
  | zero =>
      intro v hv
      simp only [contam, Finset.mem_sdiff, Finset.mem_univ, true_and,
        mem_rowOcc] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  | succ t ih =>
      intro v hv
      have hv' : v ∈ step (rowOcc n (t + 1)) (contam (rowOcc n) t) := hv
      simp only [step, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_rowOcc] at hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv' with ⟨hvC, hvocc⟩ | ⟨hvocc, u, hu, hadj⟩
      · have := ih hvC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        omega
      · obtain ⟨huC, huocc⟩ := hu
        have hu := ih huC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hrow := adj_row_le hadj
        omega

/-- The row sweep clears the grid after `n - 1` rounds: `n` lions
(one per column) suffice, under the definitions above. -/
theorem main_subcase (n : ℕ) :
    contam (rowOcc n) (n - 1) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  have h := contam_rowOcc_subset (n := n) (n - 1) hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hvlt := v.1.isLt
  omega

#print axioms step_disjoint_occ
#print axioms step_empty
#print axioms sdiff_subset_step
#print axioms contam_rowOcc_subset
#print axioms main_subcase

end LionsCS
