import Mathlib.Tactic

/-!
# Random-Edge on an acyclic orientation: expected-steps potential

Iteration 44, Left to Solve biology problem
`random-edge-auso-semismooth-fitness-landscape`.

Honest scope: this file does **not** improve either known bound
`2^{Ω(√(n log n))} ≤ E(n) ≤ O(1.8^n)` for the maximum expected
Random-Edge walk length on an acyclic unique sink orientation (AUSO)
of the `n`-cube, and does not decide whether `E(n) = 2^{o(n)}`.  It is
explicitly non-progress against that open problem.  It formalises the
exact expected-remaining-steps potential underlying the statement, in
a finite acyclic orientation certified by a height function:

1. `expSteps` is defined by well-founded recursion on the height:
   `0` at a sink, otherwise `1` plus the average of `expSteps` over
   the out-neighbours (the Random-Edge harmonic equation).
2. `expSteps_nonneg`, `expSteps_le_height`: `0 ≤ expSteps v ≤ h v`.
   In particular a height bound `h v ≤ N` gives `expSteps v ≤ N`
   (for the cube this recovers only the trivial path-length bound,
   weaker than the known `O(1.8^n)`).
3. `expSteps_unique`: any function satisfying the same harmonic
   equation equals `expSteps`.
4. Exact linear-landscape subcase on the cube `{0,1}^n`: if the
   out-neighbours of `v` are the vertices obtained by flipping one
   `0` to `1` (fitness = number of `1`s, a semismooth landscape),
   then `expSteps v` is exactly the number of `0`s in `v`; hence the
   maximum over starting vertices is exactly `n`, attained at the
   all-`0` vertex.

No AUSO-specific structure (unique sink on every face, semismoothness)
is used beyond acyclicity via the height function, and no bound for
general AUSOs beyond the trivial height bound is claimed.
-/

namespace RandomEdge44

variable {V : Type*}

/-- Expected remaining Random-Edge steps from `v`, where `out v` is the
finset of out-neighbours and `h` is a height function strictly
decreasing along every out-edge (certifying acyclicity).  Defined by
well-founded recursion on `h v`: `0` at a sink, otherwise `1` plus the
average over out-neighbours. -/
noncomputable def expSteps (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) (v : V) : ℚ :=
  if _hout : (out v).Nonempty then
    1 + (∑ w ∈ (out v).attach, expSteps out h hdec w.1) / (out v).card
  else
    0
termination_by h v
decreasing_by exact hdec v w.1 w.2

/-- At a sink the expected remaining number of steps is `0`. -/
theorem expSteps_sink (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) {v : V} (hv : out v = ∅) :
    expSteps out h hdec v = 0 := by
  rw [expSteps]
  simp [hv]

/-- The harmonic equation at a non-sink: one step plus the average of
the expected remaining steps over the out-neighbours. -/
theorem expSteps_eq_of_nonempty (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) {v : V}
    (hv : (out v).Nonempty) :
    expSteps out h hdec v
      = 1 + (∑ w ∈ (out v).attach, expSteps out h hdec w.1)
          / (out v).card := by
  rw [expSteps]
  simp [hv]

/-- The expected remaining number of steps is nonnegative. -/
theorem expSteps_nonneg (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) (v : V) :
    0 ≤ expSteps out h hdec v := by
  have key : ∀ k v, h v = k → 0 ≤ expSteps out h hdec v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases hout : (out v).Nonempty
      · rw [expSteps_eq_of_nonempty out h hdec hout]
        apply add_nonneg zero_le_one
        apply div_nonneg _ (Nat.cast_nonneg _)
        apply Finset.sum_nonneg
        rintro ⟨w, hw⟩ _
        exact ih (h w) (by rw [← hv]; exact hdec v w hw) w rfl
      · rw [expSteps]
        simp [hout]
  exact key (h v) v rfl

/-- The expected remaining number of steps is at most the height:
every Random-Edge step strictly decreases the height, so no walk, and
hence no expectation, exceeds `h v` steps. -/
theorem expSteps_le_height (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) (v : V) :
    expSteps out h hdec v ≤ h v := by
  have key : ∀ k v, h v = k → expSteps out h hdec v ≤ h v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases hout : (out v).Nonempty
      ·
        have hcard : (0 : ℚ) < (out v).card := by
          exact_mod_cast Finset.card_pos.mpr hout
        have hsum : (∑ w ∈ (out v).attach, expSteps out h hdec w.1)
            ≤ (out v).card * ((h v : ℚ) - 1) := by
          calc (∑ w ∈ (out v).attach, expSteps out h hdec w.1)
              ≤ ∑ _w ∈ (out v).attach, ((h v : ℚ) - 1) := by
                apply Finset.sum_le_sum
                rintro ⟨w, hw⟩ _
                have h1 : expSteps out h hdec w ≤ h w :=
                  ih (h w) (by rw [← hv]; exact hdec v w hw) w rfl
                have h2 : h w + 1 ≤ h v := hdec v w hw
                have h3 : (h w : ℚ) ≤ (h v : ℚ) - 1 := by
                  have : ((h w + 1 : ℕ) : ℚ) ≤ (h v : ℚ) := by exact_mod_cast h2
                  push_cast at this
                  linarith
                linarith
            _ = (out v).card * ((h v : ℚ) - 1) := by
                rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        rw [expSteps_eq_of_nonempty out h hdec hout]
        have hdiv : (∑ w ∈ (out v).attach, expSteps out h hdec w.1)
            / (out v).card ≤ (h v : ℚ) - 1 := by
          rw [div_le_iff₀ hcard]
          linarith [hsum]
        linarith
      · rw [expSteps]
        simp only [hout, dif_neg, not_false_eq_true]
        exact Nat.cast_nonneg _
  exact key (h v) v rfl

/-- A height bound bounds the expected remaining steps.  For the
`n`-cube with height given by a topological rank this is only the
trivial `≤ 2^n`-style path-length bound, weaker than the known
`O(1.8^n)` bound for AUSOs; no improvement is claimed. -/
theorem expSteps_le_of_height_le (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) {v : V} {N : ℕ}
    (hv : h v ≤ N) :
    expSteps out h hdec v ≤ N :=
  le_trans (expSteps_le_height out h hdec v) (by exact_mod_cast hv)

/-- Uniqueness of the harmonic potential: any function satisfying the
Random-Edge equation (`0` at sinks, `1` plus the out-neighbour average
elsewhere) equals `expSteps`. -/
theorem expSteps_unique (out : V → Finset V) (h : V → ℕ)
    (hdec : ∀ v w, w ∈ out v → h w < h v) (f : V → ℚ)
    (hf : ∀ v, f v = if (out v).Nonempty then
      1 + (∑ w ∈ (out v).attach, f w.1) / (out v).card else 0)
    (v : V) :
    f v = expSteps out h hdec v := by
  have key : ∀ k v, h v = k → f v = expSteps out h hdec v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases hout : (out v).Nonempty
      · rw [hf v, if_pos hout, expSteps_eq_of_nonempty out h hdec hout]
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        rintro ⟨w, hw⟩ _
        exact ih (h w) (by rw [← hv]; exact hdec v w hw) w rfl
      · rw [hf v, if_neg hout, expSteps]
        simp [hout]
  exact key (h v) v rfl

/-! ## Exact linear landscape on the cube -/

/-- Number of `0` coordinates of a cube vertex. -/
def zeros {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i, if v i = false then 1 else 0

/-- Out-neighbours in the linear landscape (fitness = number of `1`s):
flip one `0` coordinate to `1`. -/
def linearOut {n : ℕ} (v : Fin n → Bool) : Finset (Fin n → Bool) :=
  (Finset.univ.filter (fun i => v i = false)).image
    (fun i => Function.update v i true)

theorem zeros_le {n : ℕ} (v : Fin n → Bool) : zeros v ≤ n := by
  unfold zeros
  calc (∑ i, if v i = false then 1 else 0)
      ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by split <;> omega
    _ = n := by simp

theorem zeros_all_false {n : ℕ} : zeros (fun _ : Fin n => false) = n := by
  simp [zeros]

/-- Flipping a `0` coordinate to `1` decreases the zero count by
exactly one. -/
theorem zeros_update_succ {n : ℕ} {v : Fin n → Bool} {i : Fin n}
    (hi : v i = false) :
    zeros (Function.update v i true) + 1 = zeros v := by
  unfold zeros
  rw [← Finset.add_sum_erase Finset.univ
        (fun j => if Function.update v i true j = false then 1 else 0)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun j => if v j = false then 1 else 0) (Finset.mem_univ i)]
  have hsum : (∑ j ∈ Finset.univ.erase i,
        if Function.update v i true j = false then 1 else 0)
      = ∑ j ∈ Finset.univ.erase i, if v j = false then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji]
  rw [hsum]
  simp [Function.update_self, hi]
  omega

theorem linearOut_height_dec {n : ℕ} (v w : Fin n → Bool)
    (hw : w ∈ linearOut v) : zeros w < zeros v := by
  unfold linearOut at hw
  rw [Finset.mem_image] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  rw [Finset.mem_filter] at hi
  have := zeros_update_succ hi.2
  omega

/-- Exact expected Random-Edge length on the linear landscape: from
`v` it is exactly the number of `0` coordinates, since every step
flips one `0` to `1` and decreases the zero count by exactly one. -/
theorem expSteps_linear {n : ℕ} (v : Fin n → Bool) :
    expSteps linearOut zeros linearOut_height_dec v = zeros v := by
  symm
  apply expSteps_unique linearOut zeros linearOut_height_dec
    (fun v => (zeros v : ℚ)) _ v
  intro v
  by_cases hout : (linearOut v).Nonempty
  · rw [if_pos hout]
    have hcard : (0 : ℚ) < (linearOut v).card := by
      exact_mod_cast Finset.card_pos.mpr hout
    have hsum : (∑ w ∈ (linearOut v).attach, (zeros w.1 : ℚ))
        = (linearOut v).card * ((zeros v : ℚ) - 1) := by
      calc (∑ w ∈ (linearOut v).attach, (zeros w.1 : ℚ))
          = ∑ _w ∈ (linearOut v).attach, ((zeros v : ℚ) - 1) := by
            apply Finset.sum_congr rfl
            rintro ⟨w, hw⟩ _
            have hlt : zeros w < zeros v := linearOut_height_dec v w hw
            unfold linearOut at hw
            rw [Finset.mem_image] at hw
            obtain ⟨i, hi, rfl⟩ := hw
            rw [Finset.mem_filter] at hi
            have h1 := zeros_update_succ hi.2
            have h2 : ((zeros (Function.update v i true) + 1 : ℕ) : ℚ)
                = (zeros v : ℚ) := by exact_mod_cast h1
            push_cast at h2
            linarith
        _ = (linearOut v).card * ((zeros v : ℚ) - 1) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    rw [hsum]
    field_simp
    ring
  · rw [if_neg hout]
    -- No out-neighbour means no `0` coordinate.
    have : zeros v = 0 := by
      by_contra hne
      apply hout
      unfold zeros at hne
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)] at hne
      push Not at hne
      obtain ⟨i, _, hi⟩ := hne
      have hvi : v i = false := by
        by_contra hcon
        simp [hcon] at hi
      exact ⟨Function.update v i true, by
        unfold linearOut
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, rfl⟩⟩
    simp [this]

/-- On the linear landscape the expected length from any starting
vertex is at most `n`. -/
theorem expSteps_linear_le {n : ℕ} (v : Fin n → Bool) :
    expSteps linearOut zeros linearOut_height_dec v ≤ n := by
  rw [expSteps_linear]
  exact_mod_cast zeros_le v

/-- On the linear landscape the maximum expected length over starting
vertices is exactly `n`, attained at the all-`0` vertex.  This is the
exact value for this one semismooth landscape only; it says nothing
about the maximum `E(n)` over all AUSOs. -/
theorem expSteps_linear_all_false {n : ℕ} :
    expSteps linearOut zeros linearOut_height_dec (fun _ : Fin n => false)
      = n := by
  rw [expSteps_linear, zeros_all_false]

end RandomEdge44

#print axioms RandomEdge44.expSteps_sink
#print axioms RandomEdge44.expSteps_eq_of_nonempty
#print axioms RandomEdge44.expSteps_nonneg
#print axioms RandomEdge44.expSteps_le_height
#print axioms RandomEdge44.expSteps_le_of_height_le
#print axioms RandomEdge44.expSteps_unique
#print axioms RandomEdge44.zeros_le
#print axioms RandomEdge44.zeros_all_false
#print axioms RandomEdge44.zeros_update_succ
#print axioms RandomEdge44.linearOut_height_dec
#print axioms RandomEdge44.expSteps_linear
#print axioms RandomEdge44.expSteps_linear_le
#print axioms RandomEdge44.expSteps_linear_all_false
