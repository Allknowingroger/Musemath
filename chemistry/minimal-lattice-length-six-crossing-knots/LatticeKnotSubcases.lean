import Mathlib.Tactic

/-!
# Cubic-lattice polygon subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`minimal-lattice-length-six-crossing-knots` (do the three
six-crossing knots need 40 steps on the cubic lattice? catalogue
known: each has a polygon of length 40, so the minimum is at most
40; exact minima 24, 30, 34, 36 for `3_1`, `4_1`, `5_1`, `5_2`).
A polygon is modelled by its list of step vectors in `Fin 3 → ℤ`,
each a unit step, summing to zero coordinatewise.  These are
elementary subcases only: unit-step coordinate bounds, parity of
the length, balance of positive and negative steps along each
axis, a crossing-pair count bound, and scale arithmetic.  They do
not identify any knot type or improve either bound; the posed
problem is untouched.
-/

namespace LatticeKnotSubcases

/-- A step vector in the cubic lattice. -/
abbrev Step := Fin 3 → ℤ

/-- A unit step: total absolute coordinate displacement one. -/
def IsUnit (v : Step) : Prop := (∑ i, |v i|) = 1

/-- A closed walk: unit steps whose coordinate sums vanish. -/
def IsClosed (steps : List Step) : Prop :=
  (∀ v ∈ steps, IsUnit v) ∧ ∀ i, (steps.map (fun v => v i)).sum = 0

/-- Sum of the coordinates of a step. -/
def coordSum (v : Step) : ℤ := ∑ i, v i

theorem coord_abs_le_one {v : Step} (hv : IsUnit v) (i : Fin 3) :
    |v i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => |v j|)
    (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  rw [hv] at h
  exact h

theorem coord_mem {v : Step} (hv : IsUnit v) (i : Fin 3) :
    v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  have h := abs_le.mp (coord_abs_le_one hv i)
  omega

theorem abs_coordSum {v : Step} (hv : IsUnit v) :
    |coordSum v| = 1 := by
  have h0 := coord_mem hv 0
  have h1 := coord_mem hv 1
  have h2 := coord_mem hv 2
  unfold coordSum IsUnit at *
  rw [Fin.sum_univ_three] at hv ⊢
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> simp [h0, h1, h2] at hv ⊢

theorem coordSum_eq {v : Step} (hv : IsUnit v) :
    coordSum v = 1 ∨ coordSum v = -1 := by
  have h := abs_coordSum hv
  have hne : coordSum v ≠ 0 := by
    intro hz; simp [hz] at h
  have hle := abs_le.mp h.le
  omega

theorem sum_coordSum {steps : List Step}
    (hclosed : ∀ i, (steps.map (fun v => v i)).sum = 0) :
    (steps.map coordSum).sum = 0 := by
  have key : (steps.map coordSum).sum =
      ∑ i, (steps.map (fun v => v i)).sum := by
    clear hclosed
    induction steps with
    | nil => simp
    | cons v rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold coordSum
      exact (Finset.sum_add_distrib).symm
  rw [key]
  exact Finset.sum_eq_zero (fun i _ => hclosed i)

theorem even_length_of_sum_zero {l : List ℤ}
    (hl : ∀ x ∈ l, x = 1 ∨ x = -1) (hsum : l.sum = 0) :
    Even l.length := by
  have hcast : ((l.sum : ℤ) : ZMod 2) = (l.length : ZMod 2) := by
    clear hsum
    induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.sum_cons, List.length_cons] at *
      have hx := hl x (by simp)
      have hrest : ∀ y ∈ rest, y = 1 ∨ y = -1 :=
        fun y hy => hl y (List.mem_cons_of_mem x hy)
      rw [Int.cast_add, ih hrest]
      rcases hx with rfl | rfl <;> simp [Nat.cast_add, add_comm]
  rw [hsum] at hcast
  simp only [Int.cast_zero] at hcast
  have : (2 : ℕ) ∣ l.length := by
    exact (ZMod.natCast_eq_zero_iff l.length 2).mp hcast.symm
  exact even_iff_two_dvd.mpr this

/-- A closed cubic-lattice walk has even length (bipartite parity). -/
theorem even_length {steps : List Step} (h : IsClosed steps) :
    Even steps.length := by
  have h1 : ∀ x ∈ steps.map coordSum, x = 1 ∨ x = -1 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact coordSum_eq (h.1 v hv)
  have h2 := even_length_of_sum_zero h1 (sum_coordSum h.2)
  rwa [List.length_map] at h2

theorem length_ne_odd {steps : List Step} (h : IsClosed steps)
    {k : ℕ} : steps.length ≠ 2 * k + 1 := by
  intro hlen
  obtain ⟨m, hm⟩ := even_length h
  omega

theorem four_le_length_of_three_le {steps : List Step}
    (h : IsClosed steps) (h3 : 3 ≤ steps.length) :
    4 ≤ steps.length := by
  obtain ⟨m, hm⟩ := even_length h
  omega

/-- Coordinate sum of a walk is the difference of the counts of
positive and negative steps along that axis. -/
theorem axis_sum_eq {steps : List Step} (hunit : ∀ v ∈ steps, IsUnit v)
    (i : Fin 3) :
    (steps.map (fun v => v i)).sum =
      (steps.countP (fun v => v i = 1) : ℤ) -
        (steps.countP (fun v => v i = -1) : ℤ) := by
  induction steps with
  | nil => simp
  | cons v rest ih =>
    have hv := hunit v (by simp)
    have hrest : ∀ w ∈ rest, IsUnit w :=
      fun w hw => hunit w (List.mem_cons_of_mem v hw)
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih hrest]
    rcases coord_mem hv i with h | h | h <;> simp [h] <;> omega

/-- In a closed walk, positive and negative steps along each axis
are equal in number. -/
theorem axis_balance {steps : List Step} (h : IsClosed steps)
    (i : Fin 3) :
    steps.countP (fun v => v i = 1) =
      steps.countP (fun v => v i = -1) := by
  have hsum := axis_sum_eq h.1 i
  rw [h.2 i] at hsum
  have : (steps.countP (fun v => v i = 1) : ℤ) =
      (steps.countP (fun v => v i = -1) : ℤ) := by omega
  exact_mod_cast this

theorem axis_count_eq {steps : List Step} (hunit : ∀ v ∈ steps, IsUnit v)
    (i : Fin 3) :
    steps.countP (fun v => v i ≠ 0) =
      steps.countP (fun v => v i = 1) +
        steps.countP (fun v => v i = -1) := by
  induction steps with
  | nil => simp
  | cons v rest ih =>
    have hv := hunit v (by simp)
    have hrest : ∀ w ∈ rest, IsUnit w :=
      fun w hw => hunit w (List.mem_cons_of_mem v hw)
    simp only [List.countP_cons]
    rw [ih hrest]
    rcases coord_mem hv i with h | h | h <;> simp [h] <;> omega

/-- The number of steps along any single axis is even. -/
theorem even_axis_count {steps : List Step} (h : IsClosed steps)
    (i : Fin 3) : Even (steps.countP (fun v => v i ≠ 0)) := by
  rw [axis_count_eq h.1 i, axis_balance h i]
  exact ⟨steps.countP (fun v => v i = -1), by ring⟩

theorem axis_count_le_length {steps : List Step} (i : Fin 3) :
    steps.countP (fun v => v i ≠ 0) ≤ steps.length :=
  List.countP_le_length

/-- Negating every step (reflection) preserves closedness. -/
theorem isClosed_neg {steps : List Step} (h : IsClosed steps) :
    IsClosed (steps.map (fun v i => -v i)) := by
  constructor
  · intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    unfold IsUnit at *
    simp only [abs_neg]
    exact h.1 v hv
  · intro i
    have key : ∀ steps : List Step,
        ((steps.map (fun v i => -v i)).map (fun v => v i)).sum =
          -(steps.map (fun v => v i)).sum := by
      intro steps
      induction steps with
      | nil => simp
      | cons v rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]; ring
    rw [key, h.2 i, neg_zero]

/-- Reversing the walk preserves closedness. -/
theorem isClosed_reverse {steps : List Step} (h : IsClosed steps) :
    IsClosed steps.reverse := by
  constructor
  · intro v hv
    exact h.1 v (List.mem_reverse.mp hv)
  · intro i
    rw [List.map_reverse, List.sum_reverse]
    exact h.2 i

/-- Displacement along an axis is bounded by the number of steps. -/
theorem abs_axis_sum_le {steps : List Step}
    (hunit : ∀ v ∈ steps, IsUnit v) (i : Fin 3) :
    |(steps.map (fun v => v i)).sum| ≤ steps.length := by
  induction steps with
  | nil => simp
  | cons v rest ih =>
    have hv := hunit v (by simp)
    have hrest : ∀ w ∈ rest, IsUnit w :=
      fun w hw => hunit w (List.mem_cons_of_mem v hw)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := coord_abs_le_one hv i
    have h2 := ih hrest
    calc |v i + (rest.map (fun v => v i)).sum|
        ≤ |v i| + |(rest.map (fun v => v i)).sum| := abs_add_le _ _
      _ ≤ 1 + (rest.length : ℤ) := by linarith
      _ = ((rest.length + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Ordered pairs of distinct segments number at most `n ^ 2`;
in particular any crossing count in a projection is so bounded. -/
theorem card_pairs_le (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card
      ≤ n ^ 2 := by
  calc (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n ^ 2 := by simp [sq]

/-- Scale arithmetic: lengths below 40 that are even top out at 38;
the known exact minima 24, 30, 34, 36 are even and below 40, and
the nonadjacent segment pairs of a 38-gon number 38 * 35 / 2. -/
theorem scale_window :
    (∀ n : ℕ, Even n → n < 40 → n ≤ 38) ∧
    Even 24 ∧ Even 30 ∧ Even 34 ∧ Even 36 ∧
    36 < 38 ∧ 38 < 40 ∧ 38 * 35 / 2 = 665 := by
  refine ⟨fun n hn hlt => ?_, by decide, by decide, by decide,
    by decide, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨m, hm⟩ := hn
  omega

theorem main_subcase {steps : List Step} (h : IsClosed steps) :
    Even steps.length ∧
    (∀ i, steps.countP (fun v => v i = 1) =
      steps.countP (fun v => v i = -1)) ∧
    (∀ i, Even (steps.countP (fun v => v i ≠ 0))) ∧
    IsClosed (steps.map (fun v i => -v i)) ∧
    IsClosed steps.reverse :=
  ⟨even_length h, axis_balance h, even_axis_count h,
    isClosed_neg h, isClosed_reverse h⟩

#print axioms coord_abs_le_one
#print axioms coord_mem
#print axioms abs_coordSum
#print axioms coordSum_eq
#print axioms sum_coordSum
#print axioms even_length_of_sum_zero
#print axioms even_length
#print axioms length_ne_odd
#print axioms four_le_length_of_three_le
#print axioms axis_sum_eq
#print axioms axis_balance
#print axioms axis_count_eq
#print axioms even_axis_count
#print axioms axis_count_le_length
#print axioms isClosed_neg
#print axioms isClosed_reverse
#print axioms abs_axis_sum_le
#print axioms card_pairs_le
#print axioms scale_window
#print axioms main_subcase

end LatticeKnotSubcases
