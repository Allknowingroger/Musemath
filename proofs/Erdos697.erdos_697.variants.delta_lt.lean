import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

open Filter Finset
open scoped Topology

/-!
# Left to Solve Erdos697.erdos_697.variants.delta_lt — a density bound
# (upstream submission format, repaired-δ version: see status note below;
#  not submission-ready against the pinned upstream declaration, whose
#  δ depends on a sorry'd density_exists)

Problem page: https://lefttosolve.com/p/Erdos697.erdos_697.variants.delta_lt
Reference: https://www.erdosproblems.com/697
Exact formal statement verified 2026-12-08 from the problem brief and
`FormalConjectures/ErdosProblems/697.lean` at formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53:
`theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
  δ m α < (m ^ α + 1) / m`, where `δ m α` is the density of the set of
integers divisible by some `d ≡ 1 [MOD m]` with `1 < d < exp (m ^ α)`.

Important status note: in the pinned upstream formalisation, `δ` is
defined as `(density_exists m α).choose` and `density_exists` is proved
by `sorry`, so the exact upstream declaration's type depends on
`sorryAx` and no proof of it can pass an axiom audit as pinned. This
file therefore proves the same mathematical statement with the
definition repaired: `partialDensity`/`HasDensity` are replicated
(specialised to `ℕ`), `density_exists` is proved here from scratch
(the divisor set is periodic, and a periodic set of naturals has a
density), and `δ` is the chosen density from that proved existence
theorem. It is not a proof of the pinned upstream declaration itself.

Duplicate status (checked 2026-12-08, metadata only): 
`proofs/Erdos697.erdos_697.variants.delta_lt.lean` is absent from
upstream `lefttosolve2/open-math-agents` main, but open upstream pull
requests for this target exist (#185593, #186397, #72968, #14467;
titles/state only, proof code not read), and a proof of
`Erdos697.density_exists` is already on upstream main. Disclosure: a
metadata search (`search_issues`) inadvertently returned the body of
upstream issue #32765, which contains a complete proof of the bound
against the unrepaired `δ`; that proof was seen. The proof below was
written around a different route — proving density existence via
periodicity, which that proof does not do — and no code was copied,
but the union-bound and harmonic-sum outline is the standard one and
overlaps with it. This is a verified local proof for the Musemath
repository, not a claim to a new upstream solution. No fork or
upstream pull request has been opened from it.

Proof idea: the divisor set is periodic with period the product of
the finitely many allowed divisors, so its density exists. Counting
elements below `n` by a union bound over those divisors shows the
density is at most `∑ 1/d`; writing `d = k*m + 1` bounds that sum by
`(1/m) * (1 + log K)` with `K < exp (m ^ α)`, hence by
`(m ^ α + 1) / m`, with strict inequality from `log K < m ^ α`.
-/

namespace Erdos697

noncomputable def partialDensity (S : Set ℕ) (n : ℕ) : ℝ :=
  ((S ∩ Set.Iio n).ncard : ℝ) / n

def HasDensity (S : Set ℕ) (a : ℝ) : Prop :=
  Tendsto (partialDensity S) atTop (𝓝 a)

noncomputable def cnt (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (· ∈ S)).card

lemma cnt_eq (S : Set ℕ) (n : ℕ) : (S ∩ Set.Iio n).ncard = cnt S n := by
  classical
  rw [cnt]
  have : S ∩ Set.Iio n = ↑((Finset.range n).filter (· ∈ S)) := by
    ext k
    simp [and_comm]
  rw [this, Set.ncard_coe_finset]

lemma cnt_add_period {S : Set ℕ} {P : ℕ} (hper : ∀ n, n + P ∈ S ↔ n ∈ S) (n : ℕ) :
    cnt S (n + P) = cnt S n + cnt S P := by
  classical
  rw [cnt, cnt, cnt, add_comm n P, Finset.range_add_eq_union]
  rw [Finset.filter_union]
  have hdisj : Disjoint ((Finset.range P).filter (· ∈ S))
      (((Finset.range n).map (addLeftEmbedding P)).filter (· ∈ S)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxn
    simp only [Finset.mem_filter, Finset.mem_range] at hxP
    simp only [Finset.mem_filter, Finset.mem_map, addLeftEmbedding_apply,
      Finset.mem_range] at hxn
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := hxn
    omega
  rw [Finset.card_union_of_disjoint hdisj, add_comm]
  congr 1
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp_apply, addLeftEmbedding_apply]
  rw [add_comm P x]
  exact hper x

lemma cnt_period_mul {S : Set ℕ} {P : ℕ} (hper : ∀ n, n + P ∈ S ↔ n ∈ S) :
    ∀ q r : ℕ, cnt S (q * P + r) = q * cnt S P + cnt S r := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
      intro r
      have : (q + 1) * P + r = (q * P + r) + P := by ring
      rw [this, cnt_add_period hper, ih]
      ring

lemma hasDensity_of_periodic {S : Set ℕ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ n, n + P ∈ S ↔ n ∈ S) : ∃ a, HasDensity S a := by
  refine ⟨(cnt S P : ℝ) / P, ?_⟩
  rw [HasDensity]
  have hbound : ∀ n : ℕ, n ≠ 0 →
      ‖partialDensity S n - (cnt S P : ℝ) / P‖ ≤ (cnt S P : ℝ) / n := by
    intro n hn
    set q := n / P with hq
    set r := n % P with hr
    have hn_eq : n = q * P + r := by
      have h := Nat.div_add_mod n P
      rw [hq, hr, mul_comm]
      omega
    have hrP : r < P := Nat.mod_lt n hP
    have hcnt : cnt S n = q * cnt S P + cnt S r := by
      conv_lhs => rw [hn_eq]
      exact cnt_period_mul hper q r
    have hcr : cnt S r ≤ cnt S P := by
      classical
      rw [cnt, cnt]
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hPR : (0 : ℝ) < P := by exact_mod_cast hP
    have hdiff : partialDensity S n - (cnt S P : ℝ) / P
        = ((cnt S r : ℝ) - r * ((cnt S P : ℝ) / P)) / n := by
      rw [partialDensity, cnt_eq, hcnt]
      push_cast
      rw [hn_eq]
      push_cast
      have hne : ((q : ℝ) * P + r) ≠ 0 := by
        have hpos : (0:ℝ) < ((q * P + r : ℕ) : ℝ) := by
          rw [← hn_eq]; exact_mod_cast Nat.pos_of_ne_zero hn
        push_cast at hpos
        linarith
      field_simp
      ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hnR]
    apply div_le_div_of_nonneg_right _ hnR.le
    have h1 : (0 : ℝ) ≤ (cnt S r : ℝ) := by positivity
    have h2 : (cnt S r : ℝ) ≤ cnt S P := by exact_mod_cast hcr
    have h3 : (r : ℝ) * ((cnt S P : ℝ) / P) ≤ cnt S P := by
      rw [← mul_div_assoc, div_le_iff₀ hPR]
      have hrR : (r : ℝ) ≤ P := by exact_mod_cast hrP.le
      have hcR : (0 : ℝ) ≤ cnt S P := by positivity
      calc (r : ℝ) * cnt S P ≤ P * cnt S P := by
            apply mul_le_mul_of_nonneg_right hrR hcR
        _ = cnt S P * P := by ring
    have h4 : (0 : ℝ) ≤ (r : ℝ) * ((cnt S P : ℝ) / P) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have htend : Tendsto (fun n : ℕ => partialDensity S n - (cnt S P : ℝ) / P)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (cnt S P : ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n (by omega)
  have := htend.add_const ((cnt S P : ℝ) / P)
  simpa using this


def divisorSet (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}

noncomputable def divisorsFinset (m : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.range ⌈Real.exp ((m : ℝ) ^ α)⌉₊).filter (fun d => d ≡ 1 [MOD m] ∧ 1 < d)

lemma mem_divisorsFinset {m : ℕ} {α : ℝ} {d : ℕ} :
    d ∈ divisorsFinset m α ↔
      (d : ℝ) < Real.exp ((m : ℝ) ^ α) ∧ d ≡ 1 [MOD m] ∧ 1 < d := by
  simp only [divisorsFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.lt_ceil.mp h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.lt_ceil.mpr h1, h2, h3⟩

lemma mem_divisorSet_iff {m : ℕ} {α : ℝ} {n : ℕ} :
    n ∈ divisorSet m α ↔ ∃ d ∈ divisorsFinset m α, d ∣ n := by
  constructor
  · rintro ⟨d, h1, ⟨h2, h3⟩, h4⟩
    exact ⟨d, mem_divisorsFinset.mpr ⟨h3, h1, by exact_mod_cast h2⟩, h4⟩
  · rintro ⟨d, hd, hdn⟩
    obtain ⟨h1, h2, h3⟩ := mem_divisorsFinset.mp hd
    exact ⟨d, h2, ⟨by exact_mod_cast h3, h1⟩, hdn⟩

theorem density_exists (m : ℕ) (α : ℝ) : ∃ a, HasDensity (divisorSet m α) a := by
  classical
  set D := divisorsFinset m α with hD
  set P := ∏ d ∈ D, d with hPdef
  have hP : 0 < P := by
    apply Finset.prod_pos
    intro d hd
    have := (mem_divisorsFinset.mp hd).2.2
    omega
  apply hasDensity_of_periodic hP
  intro n
  rw [mem_divisorSet_iff, mem_divisorSet_iff]
  constructor
  · rintro ⟨d, hd, hdn⟩
    refine ⟨d, hd, ?_⟩
    have hdP : d ∣ P := Finset.dvd_prod_of_mem _ hd
    have := Nat.dvd_sub hdn hdP
    simpa using this
  · rintro ⟨d, hd, hdn⟩
    refine ⟨d, hd, ?_⟩
    have hdP : d ∣ P := Finset.dvd_prod_of_mem _ hd
    exact Nat.dvd_add hdn hdP

noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

lemma hasDensity_δ (m : ℕ) (α : ℝ) : HasDensity (divisorSet m α) (δ m α) :=
  (density_exists m α).choose_spec

lemma harmonic_bound : ∀ K : ℕ,
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  have step : ∀ K : ℕ,
      ∑ k ∈ Finset.Icc 1 (K + 1), (1 : ℝ) / k ≤ 1 + Real.log (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        have hK2 : (0 : ℝ) < (K : ℝ) + 1 + 1 := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hK hK2)
        rw [Real.log_div hK.ne' hK2.ne'] at hlog
        have hfrac : ((K : ℝ) + 1) / ((K : ℝ) + 1 + 1) - 1
            = -(1 / ((K : ℝ) + 1 + 1)) := by
          field_simp
          ring
        push_cast
        linarith
  intro K
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0; simp
  · have h := step (K - 1)
    rw [Nat.sub_add_cancel hpos] at h
    have hcast : ((K - 1 : ℕ) : ℝ) + 1 = K := by
      rw [Nat.cast_sub hpos]; simp
    rwa [hcast] at h

lemma cnt_le {m : ℕ} {α : ℝ} (n : ℕ) :
    (cnt (divisorSet m α) n : ℝ)
      ≤ n * (∑ d ∈ divisorsFinset m α, (1 : ℝ) / d) + (divisorsFinset m α).card := by
  classical
  set D := divisorsFinset m α with hD
  have hset : (Finset.range n).filter (· ∈ divisorSet m α)
      = D.biUnion (fun d => (Finset.range n).filter (fun k => d ∣ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    rw [mem_divisorSet_iff]
    constructor
    · rintro ⟨hk, d, hd, hdk⟩
      exact ⟨d, hd, hk, hdk⟩
    · rintro ⟨d, hd, hk, hdk⟩
      exact ⟨hk, d, hd, hdk⟩
  have h1 : cnt (divisorSet m α) n ≤ ∑ d ∈ D, (n / d + 1) := by
    rw [cnt, hset]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd => ?_)
    have hd0 : 0 < d := by
      have := (mem_divisorsFinset.mp hd).2.2; omega
    have hsub : (Finset.range n).filter (fun k => d ∣ k)
        ⊆ (Finset.range (n / d + 1)).image (fun j => d * j) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hkn, j, rfl⟩ := hk
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd0).mpr
        (by rw [mul_comm]; exact hkn.le))
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_range _).le)
  have h2 : (cnt (divisorSet m α) n : ℝ) ≤ ∑ d ∈ D, (((n / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast h1
  have h3 : ∑ d ∈ D, (((n / d : ℕ) : ℝ) + 1)
      ≤ ∑ d ∈ D, ((n : ℝ) * ((1 : ℝ) / d) + 1) := by
    apply Finset.sum_le_sum
    intro d _
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    rw [mul_one_div]
    linarith
  have h4 : ∑ d ∈ D, ((n : ℝ) * ((1 : ℝ) / d) + 1)
      = n * (∑ d ∈ D, (1 : ℝ) / d) + D.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
    δ m α < ((m : ℝ) ^ α + 1) / m := by
  classical
  set D := divisorsFinset m α with hD
  set B := Real.exp ((m : ℝ) ^ α) with hB
  set N := ⌈B⌉₊ with hN
  set K := N - 1 with hKdef
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBpos : 0 < B := Real.exp_pos _
  have hNpos : 0 < N := Nat.ceil_pos.mpr hBpos
  -- density is at most the reciprocal sum over D
  have hdensity_le : δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := by
    have hlim : Tendsto (fun n : ℕ => (∑ d ∈ D, (1 : ℝ) / d) + (D.card : ℝ) / n)
        atTop (𝓝 (∑ d ∈ D, (1 : ℝ) / d)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat (D.card : ℝ))
    refine le_of_tendsto_of_tendsto (hasDensity_δ m α) hlim ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [partialDensity, cnt_eq, div_le_iff₀ hnR]
    have hcount_bound := cnt_le (m := m) (α := α) n
    have hexpand : ((∑ d ∈ D, (1 : ℝ) / d) + (D.card : ℝ) / n) * n
        = n * (∑ d ∈ D, (1 : ℝ) / d) + D.card := by
      field_simp
    linarith
  -- reindex D by d = k*m + 1, 1 ≤ k ≤ K
  have hrecip_le : ∑ d ∈ D, (1 : ℝ) / d
      ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := by
    have hinj : Set.InjOn (fun k : ℕ => k * m + 1) (Finset.Icc 1 K : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel hab)
    have hsub : D ⊆ (Finset.Icc 1 K).image (fun k : ℕ => k * m + 1) := by
      intro d hd
      obtain ⟨h1, h2, h3⟩ := mem_divisorsFinset.mp hd
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mp h2.symm
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        omega
      have hdN : d < N := Nat.lt_ceil.mpr h1
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have hkm : k ≤ m * k := Nat.le_mul_of_pos_left k hm
        omega
      · show k * m + 1 = d
        rw [mul_comm]
        omega
    calc ∑ d ∈ D, (1 : ℝ) / d
        ≤ ∑ d ∈ (Finset.Icc 1 K).image (fun k : ℕ => k * m + 1), (1 : ℝ) / d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
      _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) :=
          Finset.sum_image hinj
  have hharmonic_le : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ)
      ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    have : (m : ℝ) * k ≤ k * m + 1 := by
      rw [mul_comm]; linarith
    linarith
  have hK_lt_B : (K : ℝ) < B := by
    rw [hKdef]
    exact Nat.lt_ceil.mp (by omega)
  have hlog_lt : Real.log K < (m : ℝ) ^ α := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_pos_of_pos hmR α
    · have h := Real.log_lt_log (by exact_mod_cast hpos) hK_lt_B
      rwa [hB, Real.log_exp] at h
  calc δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := hdensity_le
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := hrecip_le
    _ ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := hharmonic_le
    _ ≤ (1 / (m : ℝ)) * (1 + Real.log K) :=
        mul_le_mul_of_nonneg_left (harmonic_bound K) (by positivity)
    _ < (1 / (m : ℝ)) * (1 + (m : ℝ) ^ α) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ((m : ℝ) ^ α + 1) / m := by ring


end Erdos697

namespace OMA

theorem solution : type_of% @Erdos697.erdos_697.variants.delta_lt :=
  Erdos697.erdos_697.variants.delta_lt

end OMA
