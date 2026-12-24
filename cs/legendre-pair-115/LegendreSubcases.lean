import Mathlib.Tactic

/-!
# Legendre pairs: necessary conditions and small examples

Own explicit definitions (the extracted statement was a draft;
not claimed as a proof of the posed target).  A binary Legendre
pair of length `ℓ` is a pair of sign sequences `a b : ZMod ℓ → ℤ`
with `paf a s + paf b s = -2` for every nonzero shift `s`, where
`paf a s = ∑ i, a i * a (i + s)` is the periodic autocorrelation.

The length-115 case is untouched.  What is proved here:
* `paf_neg`, `paf_shift`, `paf_neg_seq`, `paf_mul_unit`:
  invariances of the periodic autocorrelation;
* `sum_paf`: `∑ s, paf a s = (∑ i, a i) ^ 2`;
* `paf_zero`: for a sign sequence, `paf a 0 = ℓ`;
* `sq_add_sq_eq_two`: a Legendre pair has
  `(∑ i, a i) ^ 2 + (∑ i, b i) ^ 2 = 2`;
* `abs_sum_eq_one`: hence each sequence sum is `±1`;
* `paf_odd_of_odd`: for odd `ℓ`, every `paf a s` is odd;
* explicit Legendre pairs of lengths 3, 5, 7, 9, 11, 13
  (kernel-checked, `decide +kernel` disclosed);
* `main_subcase`: combined form.
-/

namespace LegendreSubcases

open Finset

variable {ℓ : ℕ} [NeZero ℓ]

/-- Periodic autocorrelation of a sequence indexed by `ZMod ℓ`. -/
def paf (a : ZMod ℓ → ℤ) (s : ZMod ℓ) : ℤ :=
  ∑ i, a i * a (i + s)

/-- A binary Legendre pair of length `ℓ` (own definition). -/
def IsLegendrePair (a b : ZMod ℓ → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    ∀ s : ZMod ℓ, s ≠ 0 → paf a s + paf b s = -2

theorem paf_neg (a : ZMod ℓ → ℤ) (s : ZMod ℓ) : paf a (-s) = paf a s := by
  unfold paf
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun i => a i * a (i + -s))]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_assoc, mul_comm]

theorem paf_shift (a : ZMod ℓ → ℤ) (t s : ZMod ℓ) :
    paf (fun i => a (i + t)) s = paf a s := by
  unfold paf
  dsimp only
  calc ∑ i, a (i + t) * a (i + s + t)
      = ∑ i, a (i + t) * a (i + t + s) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show i + s + t = i + t + s by ring]
    _ = ∑ i, a i * a (i + s) :=
        Equiv.sum_comp (Equiv.addRight t) (fun i => a i * a (i + s))

theorem paf_neg_seq (a : ZMod ℓ → ℤ) (s : ZMod ℓ) :
    paf (fun i => -a i) s = paf a s := by
  unfold paf
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem paf_mul_unit (a : ZMod ℓ → ℤ) (u : (ZMod ℓ)ˣ) (s : ZMod ℓ) :
    paf (fun i => a ((u : ZMod ℓ) * i)) s = paf a ((u : ZMod ℓ) * s) := by
  unfold paf
  dsimp only
  calc ∑ i, a ((u : ZMod ℓ) * i) * a ((u : ZMod ℓ) * (i + s))
      = ∑ i, a ((u : ZMod ℓ) * i) * a ((u : ZMod ℓ) * i + (u : ZMod ℓ) * s) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_add]
    _ = ∑ i, a i * a (i + (u : ZMod ℓ) * s) :=
        Equiv.sum_comp (MulAction.toPerm u)
          (fun i => a i * a (i + (u : ZMod ℓ) * s))

theorem sum_paf (a : ZMod ℓ → ℤ) : ∑ s, paf a s = (∑ i, a i) ^ 2 := by
  unfold paf
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => a i * a j)]
  apply Finset.sum_congr rfl
  intro s _
  simp

theorem paf_zero (a : ZMod ℓ → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    paf a 0 = ℓ := by
  unfold paf
  simp only [add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) ?_]
  · simp
  · intro i _
    rcases ha i with h | h <;> rw [h] <;> norm_num

theorem sq_add_sq_eq_two {a b : ZMod ℓ → ℤ} (h : IsLegendrePair a b) :
    (∑ i, a i) ^ 2 + (∑ i, b i) ^ 2 = 2 := by
  obtain ⟨ha, hb, hpair⟩ := h
  have hsum : ∑ s, (paf a s + paf b s) = 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun s => paf a s + paf b s)
      (Finset.mem_univ (0 : ZMod ℓ))]
    have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), (paf a s + paf b s)
        = ∑ _s ∈ Finset.univ.erase (0 : ZMod ℓ), (-2 : ℤ) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_erase, Finset.mem_univ] at hs
      exact hpair s hs.1
    rw [hrest, Finset.sum_const, paf_zero a ha, paf_zero b hb,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod ℓ)),
      Finset.card_univ, ZMod.card ℓ]
    have hℓ : 1 ≤ ℓ := Nat.pos_of_neZero ℓ
    simp
    omega
  rw [Finset.sum_add_distrib, sum_paf, sum_paf] at hsum
  exact hsum

theorem abs_sum_eq_one {a b : ZMod ℓ → ℤ} (h : IsLegendrePair a b) :
    |∑ i, a i| = 1 ∧ |∑ i, b i| = 1 := by
  have h2 := sq_add_sq_eq_two h
  have h1 : (∑ i, a i) ^ 2 ≤ 2 := by
    have : 0 ≤ (∑ i, b i) ^ 2 := sq_nonneg _
    omega
  have h2' : (∑ i, b i) ^ 2 ≤ 2 := by
    have : 0 ≤ (∑ i, a i) ^ 2 := sq_nonneg _
    omega
  have hx3 : (∑ i, a i) = -1 ∨ (∑ i, a i) = 0 ∨ (∑ i, a i) = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨h1ne, h2ne, h3ne⟩ := hc
    have hge : (∑ i, a i) ≥ 2 ∨ (∑ i, a i) ≤ -2 := by omega
    rcases hge with hge | hge <;> nlinarith [sq_nonneg ((∑ i, a i) - 2),
      sq_nonneg ((∑ i, a i) + 2)]
  have hy3 : (∑ i, b i) = -1 ∨ (∑ i, b i) = 0 ∨ (∑ i, b i) = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨h1ne, h2ne, h3ne⟩ := hc
    have hge : (∑ i, b i) ≥ 2 ∨ (∑ i, b i) ≤ -2 := by omega
    rcases hge with hge | hge <;> nlinarith [sq_nonneg ((∑ i, b i) - 2),
      sq_nonneg ((∑ i, b i) + 2)]
  rcases hx3 with hx | hx | hx <;> rcases hy3 with hy | hy | hy <;>
    simp [hx, hy] at h2 ⊢

theorem paf_odd_of_odd (a : ZMod ℓ → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hℓ : Odd ℓ) (s : ZMod ℓ) : Odd (paf a s) := by
  unfold paf
  have hterm : ∀ i : ZMod ℓ, a i * a (i + s) = 1 ∨ a i * a (i + s) = -1 := by
    intro i
    rcases ha i with h1 | h1 <;> rcases ha (i + s) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hmod : (∑ i, a i * a (i + s)) % 2 = ℓ % 2 := by
    rw [Finset.sum_int_mod]
    have : ∀ i ∈ (Finset.univ : Finset (ZMod ℓ)),
        (a i * a (i + s)) % 2 = 1 := by
      intro i _
      rcases hterm i with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl this]
    simp
  obtain ⟨k, hk⟩ := hℓ
  refine ⟨(∑ i, a i * a (i + s) - 1) / 2, ?_⟩
  have : (∑ i, a i * a (i + s)) % 2 = 1 := by rw [hmod, hk]; omega
  omega

instance (a b : ZMod ℓ → ℤ) : Decidable (IsLegendrePair a b) := by
  unfold IsLegendrePair
  infer_instance

/-- Explicit sign sequence from a list of `±1` values, indexed by
`ZMod ℓ` through `Fin ℓ` representatives. -/
def seqOfList {ℓ : ℕ} (l : List ℤ) : ZMod ℓ → ℤ :=
  fun i => l.getD i.val 0

theorem example_three :
    IsLegendrePair (seqOfList (ℓ := 3) [1, -1, -1]) (seqOfList (ℓ := 3) [1, -1, -1]) := by
  decide +kernel

theorem example_five :
    IsLegendrePair (seqOfList (ℓ := 5) [1, 1, -1, -1, -1])
      (seqOfList (ℓ := 5) [1, -1, 1, -1, -1]) := by
  decide +kernel

theorem example_seven :
    IsLegendrePair (seqOfList (ℓ := 7) [1, 1, -1, 1, -1, -1, -1])
      (seqOfList (ℓ := 7) [1, 1, -1, 1, -1, -1, -1]) := by
  decide +kernel

theorem example_nine :
    IsLegendrePair (seqOfList (ℓ := 9) [1, 1, 1, -1, 1, -1, -1, -1, -1])
      (seqOfList (ℓ := 9) [1, 1, -1, -1, 1, -1, 1, -1, -1]) := by
  decide +kernel

theorem example_eleven :
    IsLegendrePair (seqOfList (ℓ := 11) [1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1])
      (seqOfList (ℓ := 11) [1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1]) := by
  decide +kernel

theorem example_thirteen :
    IsLegendrePair
      (seqOfList (ℓ := 13) [1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1])
      (seqOfList (ℓ := 13) [1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1]) := by
  decide +kernel

theorem main_subcase {a b : ZMod ℓ → ℤ} (h : IsLegendrePair a b) :
    (∑ i, a i) ^ 2 + (∑ i, b i) ^ 2 = 2 ∧
      |∑ i, a i| = 1 ∧ |∑ i, b i| = 1 ∧
      ∀ s : ZMod ℓ, paf a (-s) = paf a s ∧ paf b (-s) = paf b s := by
  refine ⟨sq_add_sq_eq_two h, (abs_sum_eq_one h).1, (abs_sum_eq_one h).2, ?_⟩
  intro s
  exact ⟨paf_neg a s, paf_neg b s⟩

#print axioms paf_neg
#print axioms paf_shift
#print axioms paf_neg_seq
#print axioms paf_mul_unit
#print axioms sum_paf
#print axioms paf_zero
#print axioms sq_add_sq_eq_two
#print axioms abs_sum_eq_one
#print axioms paf_odd_of_odd
#print axioms example_three
#print axioms example_five
#print axioms example_seven
#print axioms example_nine
#print axioms example_eleven
#print axioms example_thirteen
#print axioms main_subcase

end LegendreSubcases
