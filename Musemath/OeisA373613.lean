import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Left to Solve step oeis-a373613.R1.H2.R1.H1

A positive integer `p` is practical if every `m < p` is a sum of
distinct divisors of `p`. This file proves the divisor-gap
criterion: if every divisor `d` of `p` satisfies
`d ≤ 1 + (sum of the divisors of p smaller than d)`, then `p` is
practical.

Problem page: https://lefttosolve.com/p/oeis-a373613.R1.H2.R1.H1
Source sequence: https://oeis.org/A373613

Proof idea: the ordered divisors form a complete sequence. More
generally, if a finite set `s` of naturals satisfies the gap
condition `d ≤ 1 + ∑ e ∈ s, e < d, e` for every `d ∈ s`, then every
`m ≤ ∑ e ∈ s, e` is a subset sum of `s`: remove the largest element
`a`, apply induction to the rest, and note the intervals
`[0, ∑ s']` and `[a, a + ∑ s']` overlap or touch because
`a ≤ 1 + ∑ s'`. Applying this to `s = p.divisors`, whose sum is at
least `p`, gives every `m < p` as a sum of distinct divisors.

Status note (2026-12-08): checking before proof work found that this
target already has an open upstream pull request
(`lefttosolve2/open-math-agents` PR #173182), although the proof was
absent from upstream main at check time. This file is our own proof,
written without reading that pull request's proof, and is a verified
local proof for the Musemath repository, not a claim to a new upstream
solution. No fork or upstream pull request has been opened from it.
-/

namespace Musemath.OeisA373613

/-- `x` is practical: every `m < x` is a sum of distinct divisors
of `x`. This replicates the upstream definition in
`OMA.S_oeis_a373613`. -/
def IsPractical (x : ℕ) : Prop :=
  0 < x ∧ ∀ m : ℕ, m < x → ∃ s ⊆ x.divisors, ∑ d ∈ s, d = m

/-- Complete-sequence lemma: a finite set of naturals with no
subset-sum gaps represents every `m` up to its total sum. -/
theorem subset_sum_cover_aux : ∀ n : ℕ, ∀ s : Finset ℕ, s.card = n →
    (∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (· < d), e) →
    ∀ m : ℕ, m ≤ ∑ e ∈ s, e → ∃ t ⊆ s, ∑ e ∈ t, e = m := by
  intro n
  induction n with
  | zero =>
      intro s hs _ m hm
      rw [Finset.card_eq_zero] at hs
      subst hs
      simp at hm
      exact ⟨∅, Finset.empty_subset _, by simp [hm]⟩
  | succ n ih =>
      intro s hs h m hm
      have hne : s.Nonempty := by
        rw [← Finset.card_pos, hs]
        exact Nat.succ_pos n
      set a := s.max' hne with ha_def
      have ha_mem : a ∈ s := s.max'_mem hne
      have ha_max : ∀ e ∈ s, e ≤ a := fun e he => s.le_max' e he
      set s' := s.erase a with hs'_def
      have hs'_card : s'.card = n := by
        rw [hs'_def, Finset.card_erase_of_mem ha_mem, hs]
        rfl
      -- The gap condition restricts to `s'`: removing the maximum
      -- does not change the smaller elements of any remaining `d`.
      have h' : ∀ d ∈ s', d ≤ 1 + ∑ e ∈ s'.filter (· < d), e := by
        intro d hd
        have hd_mem : d ∈ s := Finset.mem_of_mem_erase hd
        have hfilter : s'.filter (· < d) = s.filter (· < d) := by
          ext e
          simp only [hs'_def, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨-, he⟩, hed⟩
            exact ⟨he, hed⟩
          · rintro ⟨he, hed⟩
            refine ⟨⟨?_, he⟩, hed⟩
            intro hea
            subst hea
            exact absurd hed (not_lt.mpr (ha_max d hd_mem))
        rw [hfilter]
        exact h d hd_mem
      -- The gap condition at the maximum `a`, whose smaller
      -- elements in `s` are exactly `s'`.
      have ha_gap : a ≤ 1 + ∑ e ∈ s', e := by
        have hfilter : s.filter (· < a) = s' := by
          ext e
          simp only [hs'_def, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨he, hea⟩
            exact ⟨ne_of_lt hea, he⟩
          · rintro ⟨hea, he⟩
            exact ⟨he, lt_of_le_of_ne (ha_max e he) hea⟩
        have := h a ha_mem
        rwa [hfilter] at this
      have hsum : ∑ e ∈ s, e = (∑ e ∈ s', e) + a := by
        rw [hs'_def, ← Finset.add_sum_erase s (fun e => e) ha_mem]
        omega
      by_cases hm' : m ≤ ∑ e ∈ s', e
      · obtain ⟨t, ht_sub, ht_sum⟩ := ih s' hs'_card h' m hm'
        exact ⟨t, ht_sub.trans (Finset.erase_subset a s), ht_sum⟩
      · have ham : a ≤ m := by omega
        have hm_sub : m - a ≤ ∑ e ∈ s', e := by omega
        obtain ⟨t, ht_sub, ht_sum⟩ := ih s' hs'_card h' (m - a) hm_sub
        have ha_not_mem : a ∉ t := by
          intro hat
          have := ht_sub hat
          rw [hs'_def, Finset.mem_erase] at this
          exact this.1 rfl
        refine ⟨insert a t, ?_, ?_⟩
        · intro e he
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · exact ha_mem
          · exact Finset.mem_of_mem_erase (ht_sub he)
        · rw [Finset.sum_insert ha_not_mem, ht_sum]
          omega

/-- Complete-sequence lemma, without the cardinality bookkeeping. -/
theorem subset_sum_cover (s : Finset ℕ)
    (h : ∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (· < d), e)
    {m : ℕ} (hm : m ≤ ∑ e ∈ s, e) : ∃ t ⊆ s, ∑ e ∈ t, e = m :=
  subset_sum_cover_aux s.card s rfl h m hm

/-- The divisor-gap criterion for practical numbers: if every
divisor `d` of a positive integer `p` satisfies
`d ≤ 1 + (sum of the divisors of p smaller than d)`, then `p` is
practical. -/
theorem main : ∀ p : ℕ, 0 < p →
    (∀ d ∈ p.divisors, d ≤ 1 + ∑ e ∈ p.divisors.filter (fun e => e < d), e) →
    IsPractical p := by
  intro p hp hgap
  refine ⟨hp, fun m hm => ?_⟩
  apply subset_sum_cover p.divisors hgap
  have hp_mem : p ∈ p.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_refl p, ne_of_gt hp⟩
  have hp_le : p ≤ ∑ e ∈ p.divisors, e :=
    Finset.single_le_sum (fun e _ => Nat.zero_le e) hp_mem
  omega

#print axioms main

end Musemath.OeisA373613
