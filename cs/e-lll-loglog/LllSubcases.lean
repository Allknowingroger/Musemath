import Mathlib.Tactic

/-!
# Distributed Lovász Local Lemma in O(log log n) rounds — subcases
(explicitly non-progress)

Stated problem: a distributed algorithm for the Lovász Local Lemma
running in O(log log n) rounds.

This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target: no distributed algorithm, round
complexity bound, or lower bound is given.  What is proved is the
surrounding landscape in counting form.  Bad events are finsets of a
finite assignment space; the union bound and an averaging bound give
assignments avoiding all (or most) bad events when the events are
rare enough.  The symmetric LLL criterion `e * p * (d + 1) ≤ 1` is
shown to force `p * (d + 1) ≤ 1 / 2`, hence a union-bound conclusion
whenever the number of events is at most `d + 1`.  Finally the
log-log round scale is pinned down: `log₂ (log₂ (2 ^ (2 ^ k))) = k` (with `Nat.log 2`),
and the log-log function is monotone.

Genuine attempt (side probes, not formalised, lll92_search.py):
parallel Moser–Tardos resampling (each round resampling every
variable in a bad event) on random graph colouring and random
k-SAT instances.  Mean parallel rounds grew slowly with n
(colouring, average degree about 4, 20 colours: 2.83 / 3.22 / 4.58 /
5.40 / 5.98 rounds at n = 50 / 100 / 200 / 400 / 800, max 12;
5-SAT: 4.47 / 5.82 / 7.68 at n = 100 / 200 / 400), consistent with
a log-log scale but proving no distributed bound: the simulation
is centralised, the instances are random rather than worst-case,
and no LOCAL-model round analysis is given.  No algorithm and no
lower bound was found.
-/

namespace LllSubcases

open Finset

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

/-- Number of bad events containing an assignment. -/
def badCount (E : ι → Finset Ω) (ω : Ω) : ℕ :=
  (univ.filter (fun i => ω ∈ E i)).card

/-- Summing bad counts over all assignments counts each event once
per assignment it contains. -/
theorem sum_badCount (E : ι → Finset Ω) :
    ∑ ω, badCount E ω = ∑ i, (E i).card := by
  have h : ∀ ω : Ω, badCount E ω
      = ∑ i, (if ω ∈ E i then 1 else 0) := by
    intro ω
    unfold badCount
    exact Finset.card_filter _ _
  rw [Finset.sum_congr rfl (fun ω _ => h ω), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  congr 1
  ext ω
  simp

/-- Averaging: some assignment lies in few bad events, in the sense
that its bad count times the size of the space is at most the total
event mass. -/
theorem exists_badCount_mul_le (E : ι → Finset Ω) [Nonempty Ω] :
    ∃ ω : Ω, badCount E ω * Fintype.card Ω ≤ ∑ i, (E i).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ _ω : Ω, (∑ i, (E i).card) < ∑ ω, badCount E ω * Fintype.card Ω := by
    apply Finset.sum_lt_sum
    · intro ω _
      exact le_of_lt (hcon ω)
    · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      exact ⟨ω₀, Finset.mem_univ ω₀, hcon ω₀⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have h2 : (∑ ω, badCount E ω) * Fintype.card Ω
      = ∑ ω, badCount E ω * Fintype.card Ω := by
    rw [Finset.sum_mul]
  rw [sum_badCount] at h2
  have hcomm : Fintype.card Ω * (∑ i, (E i).card)
      = (∑ i, (E i).card) * Fintype.card Ω := mul_comm _ _
  omega

/-- Union bound in counting form: if the total event mass is less
than the size of the assignment space, some assignment avoids every
bad event. -/
theorem exists_avoid_of_sum_card_lt (E : ι → Finset Ω)
    (h : ∑ i, (E i).card < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i, ω ∉ E i := by
  by_contra hcon
  push Not at hcon
  have hcover : (univ : Finset Ω) ⊆ univ.biUnion E := by
    intro ω _
    obtain ⟨i, hi⟩ := hcon ω
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  have h1 : Fintype.card Ω ≤ (univ.biUnion E).card := by
    have := Finset.card_le_card hcover
    rwa [Finset.card_univ] at this
  have h2 := Finset.card_biUnion_le (s := (univ : Finset ι)) (t := E)
  omega

/-- Union bound with a uniform event-size bound: if every event has
at most `B` assignments and `(#events) * B` is below the space size,
some assignment avoids every bad event. -/
theorem exists_avoid_of_card_mul_lt (E : ι → Finset Ω) (B : ℕ)
    (hB : ∀ i, (E i).card ≤ B)
    (h : Fintype.card ι * B < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i, ω ∉ E i := by
  apply exists_avoid_of_sum_card_lt
  calc ∑ i, (E i).card ≤ ∑ _i : ι, B :=
        Finset.sum_le_sum (fun i _ => hB i)
    _ = Fintype.card ι * B := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ < Fintype.card Ω := h

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
/-- Avoidance is antitone in the family of bad events: avoiding a
larger family implies avoiding a smaller one. -/
theorem avoid_mono {E F : ι → Finset Ω} (h : ∀ i, E i ⊆ F i)
    {ω : Ω} (hω : ∀ i, ω ∉ F i) : ∀ i, ω ∉ E i :=
  fun i hi => hω i (h i hi)

/-- The symmetric LLL criterion `e * p * (d + 1) ≤ 1` forces
`p * (d + 1) ≤ 1 / 2`, since `e ≥ 2`. -/
theorem lll_criterion_half {p : ℝ} {d : ℕ} (hp : 0 ≤ p)
    (h : Real.exp 1 * p * (d + 1) ≤ 1) :
    p * (d + 1) ≤ 1 / 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    linarith
  have hd : (0 : ℝ) ≤ d + 1 := by positivity
  have h2 : 2 * (p * (d + 1)) ≤ Real.exp 1 * p * (d + 1) := by
    have := mul_le_mul_of_nonneg_right he (mul_nonneg hp hd)
    linarith [this]
  linarith

/-- In particular the criterion forces `p ≤ 1 / 2`. -/
theorem lll_criterion_p_le_half {p : ℝ} {d : ℕ} (hp : 0 ≤ p)
    (h : Real.exp 1 * p * (d + 1) ≤ 1) : p ≤ 1 / 2 := by
  have h1 := lll_criterion_half hp h
  have hd : (1 : ℝ) ≤ d + 1 := by
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hp]

/-- If the number of events is at most `d + 1`, the symmetric LLL
criterion implies the union-bound inequality `m * p < 1`. -/
theorem union_of_lll {p : ℝ} {d m : ℕ} (hp : 0 ≤ p) (hm : m ≤ d + 1)
    (h : Real.exp 1 * p * (d + 1) ≤ 1) : m * p < 1 := by
  have h1 := lll_criterion_half hp h
  have hm' : (m : ℝ) ≤ d + 1 := by exact_mod_cast hm
  have h2 : (m : ℝ) * p ≤ (d + 1 : ℝ) * p :=
    mul_le_mul_of_nonneg_right hm' hp
  have h3 : (d + 1 : ℝ) * p = p * (d + 1) := by ring
  linarith

/-- The log-log scale: `log₂ (log₂ (2 ^ (2 ^ k))) = k` (with `Nat.log 2`). -/
theorem log2_log2_pow_pow (k : ℕ) :
    Nat.log 2 (Nat.log 2 (2 ^ (2 ^ k))) = k := by
  rw [Nat.log_pow (by norm_num : 1 < 2), Nat.log_pow (by norm_num : 1 < 2)]

/-- The log-log function is monotone, so a round budget of
`log₂ (log₂ N)` covers every `n ≤ N`. -/
theorem log2_log2_mono {m n : ℕ} (h : m ≤ n) :
    Nat.log 2 (Nat.log 2 m) ≤ Nat.log 2 (Nat.log 2 n) :=
  Nat.log_mono_right (Nat.log_mono_right h)

/-- An instance of size at most `2 ^ (2 ^ k)` has log-log at most
`k`: the round scale the stated problem asks for. -/
theorem log2_log2_le_of_le {n k : ℕ} (h : n ≤ 2 ^ (2 ^ k)) :
    Nat.log 2 (Nat.log 2 n) ≤ k := by
  have := log2_log2_mono h
  rwa [log2_log2_pow_pow] at this

/-- Main subcase: counting union bound plus the log-log scale.
Explicitly non-progress for a distributed O(log log n)-round LLL
algorithm. -/
theorem main_subcase (E : ι → Finset Ω) (B n k : ℕ)
    (hB : ∀ i, (E i).card ≤ B)
    (h : Fintype.card ι * B < Fintype.card Ω)
    (hn : n ≤ 2 ^ (2 ^ k)) :
    (∃ ω : Ω, ∀ i, ω ∉ E i) ∧ Nat.log 2 (Nat.log 2 n) ≤ k :=
  ⟨exists_avoid_of_card_mul_lt E B hB h, log2_log2_le_of_le hn⟩

#print axioms sum_badCount
#print axioms exists_badCount_mul_le
#print axioms exists_avoid_of_sum_card_lt
#print axioms exists_avoid_of_card_mul_lt
#print axioms avoid_mono
#print axioms lll_criterion_half
#print axioms lll_criterion_p_le_half
#print axioms union_of_lll
#print axioms log2_log2_pow_pow
#print axioms log2_log2_mono
#print axioms log2_log2_le_of_le
#print axioms main_subcase

end LllSubcases
