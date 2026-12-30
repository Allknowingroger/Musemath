import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots

/-!
# g-gasca-maeztu-7 — subcases (explicitly non-progress)

Stated problem (title): Gasca–Maeztu conjecture for `n = 7`.
Catalogue known: proved for `n ≤ 5`; `n = 6` by a
computer-assisted proof; `n ≥ 7` open.  Own explicit definitions
below; not claimed as a proof of the posed target.  No
interpolation-configuration classification, maximal-line
structure theorem, or counterexample is formalised; only
elementary shadows: the triangular lattice / monomial count
`(n+1)(n+2)/2` (36 at `n = 7`), its three sides of `n+1`
points, lines through two points, one point per coordinate
along a non-vertical / non-horizontal line, and the univariate
vanishing principle that a polynomial of degree at most seven
with eight distinct roots is zero (the restriction-to-a-line
shadow), with interpolation uniqueness as a corollary.

Genuine attempt (side probe, gasca169_search.py, not
formalised): the triangular lattice at `n = 7` has 36 points,
294 determined lines, maximum 8 points on a line attained by
exactly 3 lines, and 24 lines with at least four points;
random small perturbations destroyed all of this (maximum
2–3 points on a line, no line with four points in five trials),
and 36 points on a parabola have no three collinear.  Nothing
here touches the classification at `n = 7`.  No proof and no
counterexample was found.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only, returned no exact-ID or exact-title issue and
no repository, but code search returned 47 hits at path/repo
level including many variant `proofs/` paths and reduction
paths on upstream main: variant-crowded at variant level, no
exact-ID proof path.  No bodies/code/diffs/handoffs read,
nothing used or copied.  Musemath-only regardless.
-/

namespace GascaMaeztu

open Finset Polynomial

/-- Triangular lattice of degree `n`: pairs `(i, j)` with
`i + j ≤ n`, as a sigma type over the first coordinate. -/
def lattice (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (n + 1)).sigma (fun i => Finset.range (n + 1 - i))

theorem card_lattice (n : ℕ) :
    (lattice n).card = ∑ i ∈ Finset.range (n + 1), (n + 1 - i) := by
  simp [lattice, Finset.card_sigma]

/-- The monomial / triangular-lattice count: twice the number
of pairs of total degree at most `n` is `(n+1)(n+2)`. -/
theorem two_mul_card_lattice (n : ℕ) :
    2 * (lattice n).card = (n + 1) * (n + 2) := by
  rw [card_lattice]
  have h1 : (∑ i ∈ Finset.range (n + 1), (n + 1 - i))
      = ∑ i ∈ Finset.range (n + 1), (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i => i + 1) (n + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have : n + 1 - 1 - i + 1 = n + 1 - i := by omega
    rw [this]
  rw [h1]
  have h2 := Finset.sum_range_id_mul_two (n + 1)
  have h3 : (∑ i ∈ Finset.range (n + 1), (i + 1))
      = (∑ i ∈ Finset.range (n + 1), i) + (n + 1) := by
    rw [Finset.sum_add_distrib]
    simp
  rw [h3]
  simp only [Nat.add_sub_cancel] at h2
  nlinarith [h2]

theorem card_lattice_seven : (lattice 7).card = 36 := by
  have h := two_mul_card_lattice 7
  omega

/-- Successive triangular counts differ by `n + 2`. -/
theorem card_lattice_succ (n : ℕ) :
    (lattice (n + 1)).card = (lattice n).card + (n + 2) := by
  have h1 := two_mul_card_lattice (n + 1)
  have h2 := two_mul_card_lattice n
  nlinarith [h1, h2]

/-- Membership in the triangular lattice is the degree bound. -/
theorem mem_lattice_iff {n i j : ℕ} :
    (⟨i, j⟩ : Σ _ : ℕ, ℕ) ∈ lattice n ↔ i + j ≤ n := by
  simp only [lattice, Finset.mem_sigma, Finset.mem_range]
  omega

/-- The three sides of the degree-seven lattice each have
eight lattice points: `(i, 0)`, `(0, j)` and `(i, 7 - i)`. -/
theorem sides_seven :
    (∀ i ≤ 7, (⟨i, 0⟩ : Σ _ : ℕ, ℕ) ∈ lattice 7) ∧
    (∀ j ≤ 7, (⟨0, j⟩ : Σ _ : ℕ, ℕ) ∈ lattice 7) ∧
    (∀ i ≤ 7, (⟨i, 7 - i⟩ : Σ _ : ℕ, ℕ) ∈ lattice 7) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> rw [mem_lattice_iff] <;> omega

/-- A line in the plane, in coefficient form. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  nontrivial : a ≠ 0 ∨ b ≠ 0

/-- Point membership on a line. -/
def Line.Mem (L : Line) (p : ℝ × ℝ) : Prop :=
  L.a * p.1 + L.b * p.2 = L.c

/-- Two distinct points lie on a common line of this form. -/
theorem exists_line_through {p q : ℝ × ℝ} (h : p ≠ q) :
    ∃ L : Line, L.Mem p ∧ L.Mem q := by
  refine ⟨⟨q.2 - p.2, p.1 - q.1, (q.2 - p.2) * p.1 + (p.1 - q.1) * p.2, ?_⟩,
    rfl, ?_⟩
  · by_contra hc
    rw [not_or, not_not, not_not] at hc
    apply h
    ext <;> linarith [hc.1, hc.2]
  · simp only [Line.Mem]
    ring

/-- Along a non-vertical line (`b ≠ 0`) the second coordinate
is determined by the first: at most one point per `x`. -/
theorem snd_eq_of_mem_of_fst_eq {L : Line} (hb : L.b ≠ 0)
    {p q : ℝ × ℝ} (hp : L.Mem p) (hq : L.Mem q) (h : p.1 = q.1) :
    p.2 = q.2 := by
  unfold Line.Mem at hp hq
  rw [h] at hp
  have : L.b * p.2 = L.b * q.2 := by linarith
  exact mul_left_cancel₀ hb this

/-- Along a non-horizontal line (`a ≠ 0`) the first coordinate
is determined by the second: at most one point per `y`. -/
theorem fst_eq_of_mem_of_snd_eq {L : Line} (ha : L.a ≠ 0)
    {p q : ℝ × ℝ} (hp : L.Mem p) (hq : L.Mem q) (h : p.2 = q.2) :
    p.1 = q.1 := by
  unfold Line.Mem at hp hq
  rw [h] at hp
  have : L.a * p.1 = L.a * q.1 := by linarith
  exact mul_left_cancel₀ ha this

/-- Hence a finite set of points on a non-vertical line has
at most as many points as distinct first coordinates. -/
theorem card_le_card_image_fst {L : Line} (hb : L.b ≠ 0)
    (s : Finset (ℝ × ℝ)) (hs : ∀ p ∈ s, L.Mem p) :
    s.card ≤ (s.image Prod.fst).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Finset.mem_image_of_mem Prod.fst hp
  · intro p hp q hq h
    ext
    · exact h
    · exact snd_eq_of_mem_of_fst_eq hb (hs p hp) (hs q hq) h

/-- Vanishing shadow at `n = 7`: a real polynomial of degree
at most seven vanishing at eight distinct points is zero.
This is the restriction-to-a-maximal-line principle. -/
theorem eq_zero_of_degree_le_seven {p : ℝ[X]} (hdeg : p.natDegree ≤ 7)
    (s : Finset ℝ) (hs : s.card = 8)
    (hroots : ∀ x ∈ s, p.eval x = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s hroots
  rw [hs]; omega

/-- Interpolation uniqueness shadow: two polynomials of degree
at most seven agreeing at eight distinct points are equal. -/
theorem eq_of_degree_le_seven_agree {p q : ℝ[X]}
    (hp : p.natDegree ≤ 7) (hq : q.natDegree ≤ 7)
    (s : Finset ℝ) (hs : s.card = 8)
    (hagree : ∀ x ∈ s, p.eval x = q.eval x) : p = q := by
  have hdeg : (p - q).natDegree ≤ 7 :=
    le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)
  have hzero : p - q = 0 := by
    apply eq_zero_of_degree_le_seven hdeg s hs
    intro x hx
    simp [hagree x hx]
  exact sub_eq_zero.mp hzero

/-- Pair-counting arithmetic: three maximal eight-point lines
account for `3 * 28 = 84` of the `630` pairs among 36 points,
so pair counting alone does not bound the number of maximal
lines tightly. -/
theorem pair_count_window :
    3 * (8 * 7 / 2) = 84 ∧ 36 * 35 / 2 = 630 ∧ 84 < 630 := by
  norm_num

theorem main_subcase :
    (lattice 7).card = 36 ∧
    (∀ p : ℝ[X], p.natDegree ≤ 7 → ∀ s : Finset ℝ, s.card = 8 →
      (∀ x ∈ s, p.eval x = 0) → p = 0) :=
  ⟨card_lattice_seven, fun _p hp s hs hr =>
    eq_zero_of_degree_le_seven hp s hs hr⟩

#print axioms two_mul_card_lattice
#print axioms card_lattice_seven
#print axioms card_lattice_succ
#print axioms sides_seven
#print axioms exists_line_through
#print axioms snd_eq_of_mem_of_fst_eq
#print axioms card_le_card_image_fst
#print axioms eq_zero_of_degree_le_seven
#print axioms eq_of_degree_le_seven_agree
#print axioms main_subcase

end GascaMaeztu
