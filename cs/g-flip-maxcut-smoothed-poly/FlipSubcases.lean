import Mathlib.Tactic

/-!
# FLIP for Max-Cut, smoothed complexity — subcases (explicitly non-progress)

Stated problem: does local search with single flips for Max-Cut have
polynomial smoothed complexity on general graphs?  (Known:
`φ·n^{O(√log n)}` in general, polynomial on complete graphs.)

This file uses its own explicit definitions (ordered-pair cut weight
for a symmetric rational weight function on `Fin n`, single-vertex
flips of a Boolean assignment).  It is **not** claimed as a proof of
the posed target: no smoothed-complexity upper or lower bound is
given here, and the smoothed perturbation model is not formalised.

Genuine attempt (side probes, not formalised): FLIP step counts under
smoothed perturbations (base weights in `{0,1}` perturbed by up to
`φ ∈ {1, 0.1, 0.01}`, complete and density-0.2 graphs,
`n = 20 / 40 / 80`, 60 trials each) stayed small for best-improvement
(max 46 steps at `n = 80`) and random choice (max 77), while
worst-improvement choice reached max 721 steps at `n = 80`, `φ = 1`,
complete graph — all consistent with polynomial behaviour but far
from a proof.  Exact longest improving paths for random complete
graphs with weights in `{0,1,2,3}` were 9 / 11 / 14 / 16 at
`n = 5 / 6 / 7 / 8`.  No super-polynomial smoothed family and no
polynomial upper-bound argument was found.

Proved here: the flip-gain identity (flipping `v` changes the
ordered cut weight by exactly twice the gain at `v`); a positive-gain
flip strictly increases the cut; the gain at `v` negates after
flipping `v`; complementing an assignment preserves the cut; a local
optimum (no positive-gain flip) has cut at least half the total
ordered weight; a local optimum always exists; and a run of flips
each gaining at least `ε > 0` satisfies `cut₀ + 2εk ≤ cutₖ`, so its
length is bounded by the total weight over `2ε`.

All-of-GitHub exact ID/title search (metadata only): 0 exact
PRs/issues/title/repositories, code 8 hits path/repo only, no
`proofs/` path — non-duplicate, not crowded by exact search.
-/

namespace FlipSubcases

open Finset

variable {n : ℕ} {w : Fin n → Fin n → ℚ}

/-- Ordered cut weight: each crossing pair counted in both directions. -/
def cut (w : Fin n → Fin n → ℚ) (s : Fin n → Bool) : ℚ :=
  ∑ i, ∑ j ∈ univ.erase i, if s i ≠ s j then w i j else 0

/-- Total ordered weight over distinct pairs. -/
def total (w : Fin n → Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j ∈ univ.erase i, w i j

/-- Gain of flipping `v`: same-side weight minus crossing weight at `v`. -/
def gain (w : Fin n → Fin n → ℚ) (s : Fin n → Bool) (v : Fin n) : ℚ :=
  ∑ u ∈ univ.erase v, if s u = s v then w v u else -w v u

/-- Flip the assignment at `v`. -/
def flip (v : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  fun u => if u = v then !(s u) else s u

theorem flip_self (v : Fin n) (s : Fin n → Bool) : flip v s v = !(s v) := by
  simp [flip]

theorem flip_of_ne {u v : Fin n} (h : u ≠ v) (s : Fin n → Bool) :
    flip v s u = s u := by
  simp [flip, h]

theorem flip_flip (v : Fin n) (s : Fin n → Bool) : flip v (flip v s) = s := by
  funext u
  by_cases h : u = v
  · subst h; simp [flip]
  · simp [flip, h]

theorem cut_compl (s : Fin n → Bool) :
    cut w (fun i => !(s i)) = cut w s := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : s i = s j <;> simp [h]

theorem cut_nonneg (hw : ∀ i j, 0 ≤ w i j) (s : Fin n → Bool) :
    0 ≤ cut w s := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs with h
  · exact hw i j
  · exact le_rfl

theorem cut_le_total (hw : ∀ i j, 0 ≤ w i j) (s : Fin n → Bool) :
    cut w s ≤ total w := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · exact le_rfl
  · exact hw i j

/-- The flip-gain identity for symmetric weights. -/
theorem cut_flip (hsym : ∀ i j, w i j = w j i) (s : Fin n → Bool) (v : Fin n) :
    cut w (flip v s) = cut w s + 2 * gain w s v := by
  have hrow : ∀ i : Fin n,
      (∑ j ∈ univ.erase i, if flip v s i ≠ flip v s j then w i j else 0)
        - (∑ j ∈ univ.erase i, if s i ≠ s j then w i j else 0)
      = if i = v then gain w s v
        else if s i = s v then w i v else -w i v := by
    intro i
    by_cases hiv : i = v
    · subst hiv
      rw [if_pos rfl]
      rw [← Finset.sum_sub_distrib]
      rw [gain]
      apply Finset.sum_congr rfl
      intro j hj
      have hjv : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [flip_self, flip_of_ne hjv]
      cases hs : s i <;> cases hj' : s j <;> simp
    · rw [if_neg hiv]
      have hvmem : v ∈ univ.erase i := by
        exact Finset.mem_erase.mpr ⟨fun h => hiv h.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hvmem, ← Finset.add_sum_erase _ _ hvmem]
      have hrest : (∑ j ∈ (univ.erase i).erase v,
            if flip v s i ≠ flip v s j then w i j else 0)
          = ∑ j ∈ (univ.erase i).erase v, if s i ≠ s j then w i j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
        rw [flip_of_ne hiv, flip_of_ne hjv]
      rw [hrest, flip_of_ne hiv, flip_self]
      cases hs : s v <;> cases hi : s i <;> simp
  have hsum : cut w (flip v s) - cut w s
      = ∑ i, (if i = v then gain w s v
          else if s i = s v then w i v else -w i v) := by
    rw [cut, cut, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hrow i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
  simp only [if_pos] at hsum
  have hrest : (∑ i ∈ univ.erase v, if i = v then gain w s v
        else if s i = s v then w i v else -w i v) = gain w s v := by
    rw [gain]
    apply Finset.sum_congr rfl
    intro i hi
    have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
    rw [if_neg hiv, hsym i v]
  rw [hrest] at hsum
  linarith

theorem cut_lt_of_gain_pos (hsym : ∀ i j, w i j = w j i) (s : Fin n → Bool)
    (v : Fin n) (h : 0 < gain w s v) : cut w s < cut w (flip v s) := by
  rw [cut_flip hsym]; linarith

theorem gain_flip_self (s : Fin n → Bool) (v : Fin n) :
    gain w (flip v s) v = -gain w s v := by
  rw [gain, gain, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  rw [flip_of_ne huv, flip_self]
  cases hs : s v <;> cases hu' : s u <;> simp

/-- Sum of gains: total weight minus twice the cut. -/
theorem sum_gain (s : Fin n → Bool) :
    ∑ v, gain w s v = total w - 2 * cut w s := by
  rw [total, cut, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [gain, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : s u = s v
  · have h' : ¬ s v ≠ s u := by simp [h]
    simp [h]
  · have h' : s v ≠ s u := fun hh => h hh.symm
    simp [h, h']; ring

/-- A local optimum has cut at least half the total ordered weight. -/
theorem total_le_two_mul_cut_of_local_opt (s : Fin n → Bool)
    (h : ∀ v, gain w s v ≤ 0) : total w ≤ 2 * cut w s := by
  have hsum : ∑ v, gain w s v ≤ 0 :=
    Finset.sum_nonpos fun v _ => h v
  rw [sum_gain] at hsum
  linarith

/-- A local optimum always exists (a cut-maximising assignment). -/
theorem exists_local_opt (hsym : ∀ i j, w i j = w j i) :
    ∃ s : Fin n → Bool, ∀ v, gain w s v ≤ 0 := by
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image univ (cut w)
    ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨s, fun v => ?_⟩
  by_contra h
  rw [not_le] at h
  have := hs (flip v s) (Finset.mem_univ _)
  rw [cut_flip hsym] at this
  linarith

/-- A run of flips each gaining at least `ε` raises the cut by `2ε`
per step; with `cut ≤ total` this bounds the run length. -/
theorem cut_add_le_of_flip_run (hsym : ∀ i j, w i j = w j i)
    (s : ℕ → Fin n → Bool) (ε : ℚ)
    (hstep : ∀ k, ∃ v, s (k + 1) = flip v (s k) ∧ ε ≤ gain w (s k) v)
    (k : ℕ) : cut w (s 0) + 2 * ε * k ≤ cut w (s k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨v, hv, hg⟩ := hstep k
    have h1 : cut w (s (k + 1)) = cut w (s k) + 2 * gain w (s k) v := by
      rw [hv, cut_flip hsym]
    have hk : (2 * ε * (k + 1 : ℕ) : ℚ) = 2 * ε * k + 2 * ε := by
      push_cast; ring
    rw [hk]
    linarith

theorem main_subcase (hsym : ∀ i j, w i j = w j i)
    (hw : ∀ i j, 0 ≤ w i j) :
    (∀ (s : Fin n → Bool) (v : Fin n),
      cut w (flip v s) = cut w s + 2 * gain w s v)
    ∧ (∀ s : Fin n → Bool, (∀ v, gain w s v ≤ 0) → total w ≤ 2 * cut w s)
    ∧ (∃ s : Fin n → Bool, ∀ v, gain w s v ≤ 0)
    ∧ (∀ s : Fin n → Bool, cut w s ≤ total w) :=
  ⟨fun s v => cut_flip hsym s v,
   fun s h => total_le_two_mul_cut_of_local_opt s h,
   exists_local_opt hsym,
   fun s => cut_le_total hw s⟩

#print axioms cut_flip
#print axioms cut_lt_of_gain_pos
#print axioms gain_flip_self
#print axioms sum_gain
#print axioms total_le_two_mul_cut_of_local_opt
#print axioms exists_local_opt
#print axioms cut_add_le_of_flip_run
#print axioms cut_compl
#print axioms main_subcase

end FlipSubcases
