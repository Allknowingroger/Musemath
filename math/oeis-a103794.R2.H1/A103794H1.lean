/-
oeis-a103794.R2.H1 — full proof.

Stated H1: for primes `p q`,
  #{x : ZMod q | (x + 1) ^ p = x ^ p} = if p ∣ q - 1 then p - 1 else 0.

Proof: `x = 0` is never a solution. For `x ≠ 0`, put
`t = (x + 1) / x`; the equation is equivalent to `t ^ p = 1`
(and `t ≠ 1` automatically), with inverse `x = (t - 1)⁻¹`.
If `p ∤ q - 1`, the order of `t` divides both the prime `p`
and `q - 1`, so `t = 1`, contradiction: no solutions.
If `p ∣ q - 1`, cyclicity of `(ZMod q)ˣ` gives an element
`g` of order `p`; its `p` powers are distinct roots of
`X ^ p - 1`, and a degree-`p` polynomial over a field has at
most `p` roots, so the roots are exactly the powers. The
solutions are `(g ^ i - 1)⁻¹` for `1 ≤ i < p`: `p - 1` of them.

Independent work; no upstream proof, PR, reduction, handoff or
review body was read or used. Crowding unverified (desk
metadata carries no open-PR count). Nothing submitted upstream
(no fork). No `sorry`/`native_decide`.
-/
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.IntegralDomain

namespace A103794

open Polynomial Finset

theorem h1 (p q : ℕ) (hp : p.Prime) [Fact q.Prime] :
    (Finset.univ.filter (fun x : ZMod q => (x + 1) ^ p = x ^ p)).card
      = if p ∣ q - 1 then p - 1 else 0 := by
  have hq : q.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.pos.ne'
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  -- Key equivalence: solutions correspond to `t = (x+1)/x` with `t^p = 1`, `t ≠ 1`.
  have key : ∀ x : ZMod q, (x + 1) ^ p = x ^ p ↔
      x ≠ 0 ∧ ((x + 1) / x) ^ p = 1 ∧ (x + 1) / x ≠ 1 := by
    intro x
    constructor
    · intro h
      have hx : x ≠ 0 := by
        rintro rfl
        simp [hp0] at h
      refine ⟨hx, ?_, ?_⟩
      · rw [div_pow, h, div_self (pow_ne_zero p hx)]
      · intro ht
        have : x + 1 = x := by
          have := congrArg (· * x) ht
          simp [div_mul_cancel₀ _ hx] at this
        exact one_ne_zero (by linear_combination this)
    · rintro ⟨hx, ht, -⟩
      have htx : (x + 1) / x * x = x + 1 := div_mul_cancel₀ _ hx
      calc (x + 1) ^ p = ((x + 1) / x * x) ^ p := by rw [htx]
        _ = ((x + 1) / x) ^ p * x ^ p := mul_pow _ _ _
        _ = x ^ p := by rw [ht, one_mul]
  by_cases hdvd : p ∣ q - 1
  · -- Case `p ∣ q - 1`: exactly `p - 1` solutions.
    rw [if_pos hdvd]
    -- An element `g` of order `p` in `(ZMod q)ˣ`.
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hζ
    set g : (ZMod q)ˣ := ζ ^ ((q - 1) / p) with hg_def
    have hgord : orderOf g = p := by
      rw [hg_def, ← hζ]
      exact orderOf_pow_orderOf_div (x := ζ) (by rw [hζ]; omega)
        (by rw [hζ]; exact hdvd)
    set γ : ZMod q := (g : ZMod q) with hγ_def
    have hγ0 : γ ≠ 0 := Units.ne_zero g
    have hγp : γ ^ p = 1 := by
      rw [hγ_def, ← Units.val_pow_eq_pow_val, ← hgord, pow_orderOf_eq_one]
      rfl
    -- Powers `γ^i`, `i < p`, are distinct.
    have hγinj : ∀ i j : ℕ, i < p → j < p → γ ^ i = γ ^ j → i = j := by
      intro i j hi hj hij
      have hgu : g ^ i = g ^ j := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        exact hij
      exact pow_injOn_Iio_orderOf (by rw [hgord]; exact hi)
        (by rw [hgord]; exact hj) hgu
    have hγne : ∀ i : ℕ, 1 ≤ i → i < p → γ ^ i ≠ 1 := by
      intro i hi1 hip h1
      have : i = 0 := hγinj i 0 hip (by omega) (by rw [h1, pow_zero])
      omega
    -- Every root of `X^p - 1` is a power of `γ`.
    have hroot : ∀ t : ZMod q, t ^ p = 1 → ∃ i : ℕ, i < p ∧ t = γ ^ i := by
      intro t ht
      by_contra hcon
      push Not at hcon
      -- The `p` powers together with `t` are `p + 1` distinct roots.
      set P : (ZMod q)[X] := X ^ p - C 1 with hP_def
      have hPdeg : P.natDegree = p := natDegree_X_pow_sub_C
      have hP0 : P ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hPdeg
        omega
      have hmem : ∀ s : ZMod q, s ^ p = 1 → s ∈ P.roots.toFinset := by
        intro s hs
        rw [Multiset.mem_toFinset, mem_roots hP0]
        simp [hP_def, hs]
      have hsub : insert t ((Finset.range p).image (fun i => γ ^ i))
          ⊆ P.roots.toFinset := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hs
        rcases hs with rfl | ⟨i, -, rfl⟩
        · exact hmem _ ht
        · apply hmem
          rw [← pow_mul, mul_comm, pow_mul, hγp, one_pow]
      have hcard_img : ((Finset.range p).image (fun i => γ ^ i)).card = p := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj hij
        exact hγinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
      have ht_notin : t ∉ (Finset.range p).image (fun i => γ ^ i) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro i hi
        exact fun h => hcon i hi h.symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ht_notin, hcard_img] at hle
      have hroots_le : P.roots.toFinset.card ≤ p := by
        calc P.roots.toFinset.card ≤ Multiset.card P.roots :=
              Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = p := hPdeg
      omega
    -- The solution set is the image of `i ↦ (γ^i - 1)⁻¹` on `Ico 1 p`.
    have hset : Finset.univ.filter (fun x : ZMod q => (x + 1) ^ p = x ^ p)
        = (Finset.Ico 1 p).image (fun i => (γ ^ i - 1)⁻¹) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hx
        obtain ⟨hx0, ht, ht1⟩ := (key x).mp hx
        obtain ⟨i, hip, hti⟩ := hroot _ ht
        have hi1 : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · simp at hti
            exact absurd hti ht1
          · exact h
        refine ⟨i, ⟨hi1, hip⟩, ?_⟩
        rw [← hti]
        have h1 : (x + 1) / x - 1 = x⁻¹ := by
          field_simp
          ring
        rw [h1, inv_inv]
      · rintro ⟨i, ⟨hi1, hip⟩, rfl⟩
        have hγi : γ ^ i ≠ 1 := hγne i hi1 hip
        have hsub0 : γ ^ i - 1 ≠ 0 := sub_ne_zero.mpr hγi
        refine (key _).mpr ⟨inv_ne_zero hsub0, ?_, ?_⟩
        · have ht : ((γ ^ i - 1)⁻¹ + 1) / (γ ^ i - 1)⁻¹ = γ ^ i := by
            field_simp
            ring
          rw [ht, ← pow_mul, mul_comm, pow_mul, hγp, one_pow]
        · have ht : ((γ ^ i - 1)⁻¹ + 1) / (γ ^ i - 1)⁻¹ = γ ^ i := by
            field_simp
            ring
          rw [ht]
          exact hγi
    rw [hset, Finset.card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj hij
    have : γ ^ i - 1 = γ ^ j - 1 := inv_inj.mp hij
    exact hγinj i j (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hj).2 (by linear_combination this)
  · -- Case `p ∤ q - 1`: no solutions.
    rw [if_neg hdvd]
    have hempty : Finset.univ.filter (fun x : ZMod q => (x + 1) ^ p = x ^ p)
        = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      obtain ⟨hx0, ht, ht1⟩ := (key x).mp hx
      set t : ZMod q := (x + 1) / x with ht_def
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0] at ht
        simp [hp0] at ht
      set u : (ZMod q)ˣ := Units.mk0 t ht0 with hu_def
      have hup : u ^ p = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        exact ht
      have hord_dvd_p : orderOf u ∣ p :=
        orderOf_dvd_iff_pow_eq_one.mpr hup
      have hord_dvd_q : orderOf u ∣ q - 1 := by
        have h := orderOf_dvd_card (x := u)
        rwa [ZMod.card_units] at h
      rcases hp.eq_one_or_self_of_dvd _ hord_dvd_p with h1 | h1
      · rw [orderOf_eq_one_iff] at h1
        apply ht1
        have : (u : ZMod q) = 1 := by rw [h1]; rfl
        exact this
      · exact hdvd (h1 ▸ hord_dvd_q)
    rw [hempty, Finset.card_empty]

#print axioms h1

end A103794
