import OMAReductions.R_oeis_a053194_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a053194.R1.H1: hypothesis H1 of
-- reduction oeis-a053194.R1
-- Credit: @Allknowingroger
--
--
-- # Left to Solve step oeis-a053194.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a053194.R1`: for every `k` with
-- `1 < cototient k`, where
-- `cototient k = k - Nat.totient k`, we have
-- `k ≤ (cototient k)^2`, and if equality holds
-- then `cototient k` is prime. The remaining
-- hypotheses `H2` and `H3` of the reduction are
-- not proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a053194.R1.H1
-- Source sequence: https://oeis.org/A053194
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `cototient` as below and `H1` the
-- statement above (statement `sorry` count 1,
-- only statement `main`; reductions `sorry`
-- count 0).
--
-- Proof: let `p` be the least prime factor of
-- `k` and write `k = p * m`. If `m = 1` then
-- `k` is prime and `cototient k = 1`, contrary
-- to hypothesis, so `m ≥ 2` and hence
-- `p ≤ m`. The `m` multiples of `p` below `k`
-- are all non-coprime to `k`, so counting
-- coprime residues gives
-- `Nat.totient k + m ≤ k`, i.e.
-- `m ≤ cototient k`. Therefore
-- `k = p * m ≤ m * m ≤ (cototient k)^2`. If
-- equality holds then `cototient k = m` and
-- `p = m`, so `cototient k = p` is prime.
--
-- Duplicate status:
-- `proofs/oeis-a053194.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 3127 chars,
-- `sorry` count 0), and exact-title pull
-- request #111155 by @ehsanmok is closed and
-- merged (title/state/author only, body
-- filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports and
-- `main`/`H1`/`H2`/`H3` types only, with proof
-- lines suppressed. No upstream proof, pull
-- request or reduction proof body was read, and
-- no code was copied. This is our own proof,
-- not a claim to a new upstream solution.

namespace OeisA053194H1

def cototient (k : ℕ) : ℕ := k - Nat.totient k

theorem h1 : ∀ k : ℕ, 1 < cototient k →
    k ≤ (cototient k) ^ 2 ∧ (k = (cototient k) ^ 2 → (cototient k).Prime) := by
  intro k hk
  obtain ⟨c, hc⟩ : ∃ c, c = cototient k := ⟨_, rfl⟩
  rw [← hc] at hk ⊢
  have hφ : Nat.totient k ≤ k := Nat.totient_le k
  have hk2 : 2 ≤ k := by
    rw [hc] at hk; unfold cototient at hk; omega
  set p := k.minFac with hp
  have hpprime : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ k := Nat.minFac_dvd k
  obtain ⟨m, hm⟩ := hpdvd
  -- m ≥ 2: else k = p prime and c = 1
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have hm2 : 2 ≤ m := by
    by_contra h
    push Not at h
    have hm1 : m = 1 := by omega
    subst hm1
    have hkp : k = p := by rw [hm]; simp
    rw [hc, hkp] at hk
    unfold cototient at hk
    rw [Nat.totient_prime hpprime] at hk
    have := hpprime.two_le
    omega
  have hpm : p ≤ m := by
    have h := Nat.minFac_le_of_dvd hm2 (m := m) (n := k) ⟨p, by rw [hm, Nat.mul_comm]⟩
    exact h
  -- m ≤ c via counting multiples of p
  have hmc : m ≤ c := by
    have hcount : Nat.totient k + m ≤ k := by
      have htot : Nat.totient k = ((Finset.range k).filter (Nat.Coprime k)).card := Nat.totient_eq_card_coprime k
      rw [htot]
      have hsub : (Finset.range k).filter (Nat.Coprime k) ∪
          (Finset.range m).image (p * ·) ⊆ Finset.range k := by
        intro a ha
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_image] at ha ⊢
        rcases ha with ⟨h, -⟩ | ⟨j, hj, rfl⟩
        · exact h
        · rw [hm]
          have hp0 : 0 < p := hpprime.pos
          calc p * j < p * m := by exact (Nat.mul_lt_mul_left hp0).mpr hj
            _ = p * m := rfl
      have hdisj : Disjoint ((Finset.range k).filter (Nat.Coprime k))
          ((Finset.range m).image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        simp only [Finset.mem_image, Finset.mem_range] at hb
        obtain ⟨j, -, rfl⟩ := hb
        have hcop := ha.2
        -- p ∣ k and p ∣ p*j, coprime forces p ∣ 1 unless... gcd k (p*j) divisible by p
        have hdvd : p ∣ Nat.gcd k (p * j) :=
          Nat.dvd_gcd ⟨m, hm⟩ (Dvd.intro j rfl)
        rw [hcop] at hdvd
        have := hpprime.two_le
        exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hcard
      have himg : ((Finset.range m).image (p * ·)).card = m := by
        rw [Finset.card_image_of_injective _ (fun a b hab =>
          Nat.mul_left_cancel hpprime.pos hab), Finset.card_range]
      omega
    rw [hc]; unfold cototient; omega
  constructor
  · calc k = p * m := hm
      _ ≤ m * m := Nat.mul_le_mul_right m hpm
      _ ≤ c * c := Nat.mul_le_mul hmc hmc
      _ = c ^ 2 := by ring
  · intro heq
    -- c = m and p = m
    have hcm : c ≤ m := by
      by_contra h
      push Not at h
      have h1 : m * m < c * c := lt_of_lt_of_le (mul_lt_mul_of_pos_right h hmpos) (Nat.mul_le_mul_left c (le_of_lt h))
      have h2 : p * m ≤ m * m := Nat.mul_le_mul_right m hpm
      rw [hm] at heq
      have : c ^ 2 = c * c := by ring
      omega
    have hceqm : c = m := le_antisymm hcm hmc
    have hpeqm : p = m := by
      rw [hm, hceqm] at heq
      have : p * m = m * m := by
        have h : m ^ 2 = m * m := by ring
        omega
      exact Nat.mul_right_cancel hmpos this
    rw [hceqm, ← hpeqm]
    exact hpprime

end OeisA053194H1

theorem OMA.solution : OMA.R_oeis_a053194_R1.H1 :=
  OeisA053194H1.h1
