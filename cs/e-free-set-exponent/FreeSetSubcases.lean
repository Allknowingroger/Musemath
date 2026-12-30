import Mathlib.Tactic

/-!
Non-progress subcases for `e-free-set-exponent`, under own
explicit definitions.  The posed question -- the largest exponent
`α` such that every straight-line drawing of a planar graph on
`n` vertices contains a free set (no three vertices collinear) of
size `n ^ α`, catalogue known `1/2 ≤ α ≤ 0.9859` -- is untouched.
No exponent bound, upper or lower, is proved.  What is proved is
only the elementary calculus around it: free sets are hereditary,
sets of at most two points are free, points on a parabola form a
free set of any prescribed size, a free set meets every horizontal
or vertical line in at most two points (so a free set using `m`
rows has at most `2 * m` points, and two rows allow at most four),
collinearity is preserved by translations and nonzero scalings, a
largest free subset exists, and every point outside an
inclusion-maximal free set lies on a line through two of its
points.
-/

namespace FreeSetSubcases

open Finset

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Three points are collinear when the signed area of the
triangle they span vanishes. -/
def Collinear (a b c : Pt) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1)

/-- A finite set of points is free when no three distinct points
of it are collinear. -/
def Free (S : Finset Pt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear a b c

theorem free_subset {S T : Finset Pt} (hST : S ⊆ T) (hT : Free T) :
    Free S :=
  fun a ha b hb c hc => hT a (hST ha) b (hST hb) c (hST hc)

theorem free_empty : Free (∅ : Finset Pt) := by
  intro a ha
  simp at ha

theorem free_of_card_le_two {S : Finset Pt} (hS : S.card ≤ 2) :
    Free S := by
  intro a ha b hb c hc hab hac hbc _
  have hsub : ({a, b, c} : Finset Pt) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Finset Pt).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have := card_le_card hsub
  omega

theorem collinear_self_left (a c : Pt) : Collinear a a c := by
  simp [Collinear]

theorem collinear_self_mid (a b : Pt) : Collinear a b a := by
  simp [Collinear]

theorem collinear_self_right (a b : Pt) : Collinear a b b := by
  unfold Collinear
  ring

theorem collinear_swap_right {a b c : Pt} (h : Collinear a b c) :
    Collinear a c b := by
  unfold Collinear at *
  linarith

theorem collinear_swap_left {a b c : Pt} (h : Collinear a b c) :
    Collinear b a c := by
  unfold Collinear at *
  linear_combination -h

/-- Points on the parabola `y = x ^ 2`. -/
def parab (t : ℝ) : Pt := (t, t ^ 2)

theorem parab_injective : Function.Injective parab := by
  intro s t h
  have := congrArg Prod.fst h
  simpa [parab] using this

theorem not_collinear_parab {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ¬ Collinear (parab a) (parab b) (parab c) := by
  intro h
  unfold Collinear parab at h
  simp only [] at h
  have hfact : (b - a) * (c - a) * (c - b) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfact with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hab (by linarith [sub_eq_zero.mp h2])
    · exact hac (by linarith [sub_eq_zero.mp h2])
  · exact hbc (by linarith [sub_eq_zero.mp h1])

theorem free_parab_image (T : Finset ℝ) :
    Free (T.image parab) := by
  intro a ha b hb c hc hab hac hbc hcol
  obtain ⟨x, -, rfl⟩ := mem_image.mp ha
  obtain ⟨y, -, rfl⟩ := mem_image.mp hb
  obtain ⟨z, -, rfl⟩ := mem_image.mp hc
  exact not_collinear_parab
    (fun h => hab (by rw [h])) (fun h => hac (by rw [h]))
    (fun h => hbc (by rw [h])) hcol

theorem card_parab_image (T : Finset ℝ) :
    (T.image parab).card = T.card :=
  card_image_of_injective T parab_injective

/-- A free set contained in the graph of an affine function has
at most two points: three distinct such points are collinear. -/
theorem not_three_on_line {S : Finset Pt} (hS : Free S) {m k : ℝ}
    (hline : ∀ p ∈ S, p.2 = m * p.1 + k)
    {a b c : Pt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  apply hS a ha b hb c hc hab hac hbc
  unfold Collinear
  rw [hline a ha, hline b hb, hline c hc]
  ring

theorem not_three_on_vertical {S : Finset Pt} (hS : Free S) {k : ℝ}
    (hline : ∀ p ∈ S, p.1 = k)
    {a b c : Pt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  apply hS a ha b hb c hc hab hac hbc
  unfold Collinear
  rw [hline a ha, hline b hb, hline c hc]
  ring

/-- Each horizontal fibre of a free set has at most two points. -/
theorem card_filter_snd_le_two {S : Finset Pt} (hS : Free S)
    (y : ℝ) : (S.filter (fun p => p.2 = y)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (s := S.filter (fun p => p.2 = y)) (by omega : 3 ≤ _)
  rw [card_eq_three] at hTcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hTcard
  have ha : a ∈ S.filter (fun p => p.2 = y) :=
    hTsub (by simp)
  have hb : b ∈ S.filter (fun p => p.2 = y) :=
    hTsub (by simp)
  have hc : c ∈ S.filter (fun p => p.2 = y) :=
    hTsub (by simp)
  simp only [mem_filter] at ha hb hc
  apply hS a ha.1 b hb.1 c hc.1 hab hac hbc
  unfold Collinear
  rw [ha.2, hb.2, hc.2]
  ring

theorem card_filter_fst_le_two {S : Finset Pt} (hS : Free S)
    (x : ℝ) : (S.filter (fun p => p.1 = x)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨T, hTsub, hTcard⟩ :=
    exists_subset_card_eq (s := S.filter (fun p => p.1 = x)) (by omega : 3 ≤ _)
  rw [card_eq_three] at hTcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hTcard
  have ha : a ∈ S.filter (fun p => p.1 = x) := hTsub (by simp)
  have hb : b ∈ S.filter (fun p => p.1 = x) := hTsub (by simp)
  have hc : c ∈ S.filter (fun p => p.1 = x) := hTsub (by simp)
  simp only [mem_filter] at ha hb hc
  apply hS a ha.1 b hb.1 c hc.1 hab hac hbc
  unfold Collinear
  rw [ha.2, hb.2, hc.2]
  ring

/-- A free set using only rows from `Y` has at most `2 * Y.card`
points: at most two per row. -/
theorem card_le_two_mul_card_rows {S : Finset Pt} (hS : Free S)
    {Y : Finset ℝ} (hY : ∀ p ∈ S, p.2 ∈ Y) :
    S.card ≤ 2 * Y.card := by
  have hsum : S.card =
      ∑ y ∈ Y, (S.filter (fun p => p.2 = y)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Pt => p.2)
      (t := Y) (s := S) hY]
  rw [hsum]
  calc ∑ y ∈ Y, (S.filter (fun p => p.2 = y)).card
      ≤ ∑ _y ∈ Y, 2 :=
        sum_le_sum fun y _ => card_filter_snd_le_two hS y
    _ = 2 * Y.card := by rw [sum_const, smul_eq_mul]; ring

/-- Two rows contain at most four points of a free set. -/
theorem card_le_four_of_two_rows {S : Finset Pt} (hS : Free S)
    (hY : ∀ p ∈ S, p.2 = 0 ∨ p.2 = 1) : S.card ≤ 4 := by
  have h := card_le_two_mul_card_rows hS
    (Y := ({0, 1} : Finset ℝ)) (fun p hp => by
      rcases hY p hp with h0 | h1
      · simp [h0]
      · simp [h1])
  simpa using h

/-- A free set using only columns from `X` has at most
`2 * X.card` points. -/
theorem card_le_two_mul_card_cols {S : Finset Pt} (hS : Free S)
    {X : Finset ℝ} (hX : ∀ p ∈ S, p.1 ∈ X) :
    S.card ≤ 2 * X.card := by
  have hsum : S.card =
      ∑ x ∈ X, (S.filter (fun p => p.1 = x)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Pt => p.1)
      (t := X) (s := S) hX]
  rw [hsum]
  calc ∑ x ∈ X, (S.filter (fun p => p.1 = x)).card
      ≤ ∑ _x ∈ X, 2 :=
        sum_le_sum fun x _ => card_filter_fst_le_two hS x
    _ = 2 * X.card := by rw [sum_const, smul_eq_mul]; ring

theorem collinear_translate {a b c v : Pt} :
    Collinear (a + v) (b + v) (c + v) ↔ Collinear a b c := by
  unfold Collinear
  simp only [Prod.fst_add, Prod.snd_add]
  constructor <;> intro h <;> linear_combination h

theorem collinear_smul {a b c : Pt} {t : ℝ} (ht : t ≠ 0) :
    Collinear (t • a) (t • b) (t • c) ↔ Collinear a b c := by
  unfold Collinear
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · intro h
    have h2 : t ^ 2 * ((b.1 - a.1) * (c.2 - a.2) -
        (b.2 - a.2) * (c.1 - a.1)) = 0 := by linear_combination h
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have := (mul_eq_zero.mp h2).resolve_left ht2
    linarith
  · intro h
    linear_combination t ^ 2 * h

/-- A largest free subset of a finite point set exists. -/
theorem exists_largest_free (S : Finset Pt) :
    ∃ F ⊆ S, Free F ∧
      ∀ G ⊆ S, Free G → G.card ≤ F.card := by
  classical
  obtain ⟨F, hF, hmax⟩ := exists_max_image
    (S.powerset.filter Free) Finset.card
    ⟨∅, by simp [free_empty]⟩
  simp only [mem_filter, mem_powerset] at hF
  refine ⟨F, hF.1, hF.2, fun G hGS hG => ?_⟩
  exact hmax G (by simp [hGS, hG])

/-- Every point outside an inclusion-maximal free set lies on a
line through two distinct points of the free set. -/
theorem exists_collinear_of_maximal {S F : Finset Pt}
    (hF : Free F) (hpS : ∀ p ∈ S, p ∉ F → ¬ Free (insert p F))
    {p : Pt} (hp : p ∈ S) (hpF : p ∉ F) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ Collinear a b p := by
  by_contra hcon
  push Not at hcon
  apply hpS p hp hpF
  intro x hx y hy z hz hxy hxz hyz hcol
  simp only [mem_insert] at hx hy hz
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;>
    rcases hz with rfl | hz
  · exact hxy rfl
  · -- x = p, y = p impossible; here x = p, y = p handled above,
    -- remaining: p, p, z and p, y, z patterns by cases
    exact hxy rfl
  · exact hxz rfl
  · -- p, y, z with y z in F: Collinear p y z
    exact hcon y hy z hz hyz
      (collinear_swap_right (collinear_swap_left hcol))
  · exact hyz rfl
  · -- x, p, z
    exact hcon x hx z hz hxz (collinear_swap_right hcol)
  · -- x, y, p
    exact hcon x hx y hy hxy hcol
  · exact hF x hx y hy z hz hxy hxz hyz hcol

/-- The number of triples of an `n`-point set is at most
`n.choose 3` -- in fact exactly that. -/
theorem card_triples (S : Finset Pt) :
    (S.powersetCard 3).card = S.card.choose 3 :=
  card_powersetCard 3 S

theorem scale_window :
    (1 / 2 : ℝ) < 9859 / 10000 ∧
    ∀ m : ℕ, 2 < m → 2 * m < m * m := by
  constructor
  · norm_num
  · intro m hm
    nlinarith

theorem main_subcase :
    (∀ T : Finset ℝ, Free (T.image parab) ∧
      (T.image parab).card = T.card) ∧
    (∀ S : Finset Pt, Free S →
      (∀ p ∈ S, p.2 = 0 ∨ p.2 = 1) → S.card ≤ 4) ∧
    (1 / 2 : ℝ) < 9859 / 10000 :=
  ⟨fun T => ⟨free_parab_image T, card_parab_image T⟩,
   fun _ hS hY => card_le_four_of_two_rows hS hY,
   scale_window.1⟩

end FreeSetSubcases

#print axioms FreeSetSubcases.free_subset
#print axioms FreeSetSubcases.free_of_card_le_two
#print axioms FreeSetSubcases.collinear_swap_left
#print axioms FreeSetSubcases.not_collinear_parab
#print axioms FreeSetSubcases.free_parab_image
#print axioms FreeSetSubcases.card_parab_image
#print axioms FreeSetSubcases.not_three_on_line
#print axioms FreeSetSubcases.card_filter_snd_le_two
#print axioms FreeSetSubcases.card_filter_fst_le_two
#print axioms FreeSetSubcases.card_le_two_mul_card_rows
#print axioms FreeSetSubcases.card_le_four_of_two_rows
#print axioms FreeSetSubcases.card_le_two_mul_card_cols
#print axioms FreeSetSubcases.collinear_translate
#print axioms FreeSetSubcases.collinear_smul
#print axioms FreeSetSubcases.exists_largest_free
#print axioms FreeSetSubcases.exists_collinear_of_maximal
#print axioms FreeSetSubcases.card_triples
#print axioms FreeSetSubcases.scale_window
#print axioms FreeSetSubcases.main_subcase
