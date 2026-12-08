import OMAReductions.R_oeis_a373613_R1_H2_R1
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

-- Step oeis-a373613.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a373613.R1.H2.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found an open upstream
-- pull request for this target (PR #173182), although the proof was
-- absent from upstream main at check time. This is our own proof,
-- written without reading that pull request's proof.
--
-- H1 := ∀ p : ℕ, 0 < p →
--   (∀ d ∈ p.divisors, d ≤ 1 + ∑ e ∈ p.divisors.filter (fun e => e < d), e) →
--   IsPractical p
--
-- Proof: the ordered divisors form a complete sequence; removing the
-- largest element and inducting shows every m up to the divisor sum
-- is a subset sum, and the divisor sum is at least p.

namespace OeisA373613H1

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

end OeisA373613H1

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1.H1 := by
  intro p hp hgap
  refine ⟨hp, fun m hm => ?_⟩
  apply OeisA373613H1.subset_sum_cover p.divisors hgap
  have hp_mem : p ∈ p.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_refl p, ne_of_gt hp⟩
  have hp_le : p ≤ ∑ e ∈ p.divisors, e :=
    Finset.single_le_sum (fun e _ => Nat.zero_le e) hp_mem
  omega
