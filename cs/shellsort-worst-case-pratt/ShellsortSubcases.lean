import Mathlib.Tactic

/-!
# Shellsort / Pratt step sizes — subcases

Own explicit definitions.  Explicitly non-progress: whether some
decreasing gap sequence beats Pratt's `2^a 3^b` steps (worst case
`o(n (log n)^2)`) is untouched.  We model an array `a : ℕ → ℕ` on
indices `< n`, `h`-sortedness (`a i ≤ a (i+h)` whenever `i+h < n`),
an abstract Shellsort run in which each pass outputs an `h`-sorted
array for its gap `h`, and Pratt gaps `2^a * 3^b`.  Proved:
`h`-sortedness implies `k*h`-sortedness; `1`-sortedness is exactly
pairwise sortedness; a run whose last gap is `1` ends pairwise
sorted; the reverse array is not `1`-sorted for `n ≥ 2`; Pratt gaps
include `1,2,3,4,6,8,9,12`, a pure power of two and a pure power of
three are coprime, and a Pratt gap below `n` has both exponents
below `n` (a crude bound, far from Pratt's `O((log n)^2)` count).
-/

namespace Shellsort

/-- `a` is `h`-sorted on indices `< n`. -/
def HSorted (h n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i, i + h < n → a i ≤ a (i + h)

/-- Pairwise sortedness on indices `< n`. -/
def PairwiseSorted (n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → j < n → a i ≤ a j

theorem hsorted_mul {h n : ℕ} {a : ℕ → ℕ} (ha : HSorted h n a) (k : ℕ) :
    HSorted (k * h) n a := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    have hstep : a (i + k * h) ≤ a (i + (k + 1) * h) := by
      have := ha (i + k * h) (by
        have : i + k * h + h = i + (k + 1) * h := by ring
        omega)
      rwa [show i + k * h + h = i + (k + 1) * h by ring] at this
    have hpre : a i ≤ a (i + k * h) := ih i (by
      by_cases hh : h = 0
      · simp [hh] at hi ⊢; omega
      · have he : (k + 1) * h = k * h + h := by ring
        omega)
    exact le_trans hpre hstep

theorem pairwise_of_one_sorted {n : ℕ} {a : ℕ → ℕ}
    (ha : HSorted 1 n a) : PairwiseSorted n a := by
  intro i j hij hj
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  have := hsorted_mul ha k i (by simpa using hj)
  simpa using this

theorem one_sorted_of_pairwise {n : ℕ} {a : ℕ → ℕ}
    (ha : PairwiseSorted n a) : HSorted 1 n a :=
  fun i hi => ha i (i + 1) (by omega) hi

theorem hsorted_of_pairwise {h n : ℕ} {a : ℕ → ℕ}
    (ha : PairwiseSorted n a) : HSorted h n a :=
  fun i hi => ha i (i + h) (by omega) hi

/-- Abstract Shellsort run: each pass outputs an array sorted for
its gap.  (Permutation/insertion mechanics are not modelled.) -/
inductive Run (n : ℕ) : List ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | nil (a : ℕ → ℕ) : Run n [] a a
  | cons {h : ℕ} {gs : List ℕ} {a b c : ℕ → ℕ} :
      HSorted h n b → Run n gs b c → Run n (h :: gs) a c

theorem run_append_one_sorted {n : ℕ} {gs : List ℕ} {a b : ℕ → ℕ}
    (hr : Run n (gs ++ [1]) a b) : PairwiseSorted n b := by
  induction gs generalizing a with
  | nil =>
    cases hr with
    | cons hb hrest =>
      cases hrest
      exact pairwise_of_one_sorted hb
  | cons g gs ih =>
    cases hr with
    | cons _ hrest => exact ih hrest

theorem reverse_not_one_sorted {n : ℕ} (hn : 2 ≤ n) :
    ¬ HSorted 1 n (fun i => n - 1 - i) := by
  intro h
  have := h 0 (by omega)
  simp at this
  omega

/-- A Pratt gap: of the form `2^a * 3^b`. -/
def IsPratt (h : ℕ) : Prop := ∃ a b : ℕ, h = 2 ^ a * 3 ^ b

theorem pratt_examples :
    IsPratt 1 ∧ IsPratt 2 ∧ IsPratt 3 ∧ IsPratt 4 ∧ IsPratt 6 ∧
    IsPratt 8 ∧ IsPratt 9 ∧ IsPratt 12 := by
  refine ⟨⟨0, 0, by norm_num⟩, ⟨1, 0, by norm_num⟩, ⟨0, 1, by norm_num⟩,
    ⟨2, 0, by norm_num⟩, ⟨1, 1, by norm_num⟩, ⟨3, 0, by norm_num⟩,
    ⟨0, 2, by norm_num⟩, ⟨2, 1, by norm_num⟩⟩

theorem coprime_pow_two_pow_three (a b : ℕ) :
    Nat.Coprime (2 ^ a) (3 ^ b) :=
  Nat.Coprime.pow a b (by norm_num)

theorem pratt_exponents_lt {h n a b : ℕ} (hh : h = 2 ^ a * 3 ^ b)
    (hn : h < n) : a < n ∧ b < n := by
  constructor
  · have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ a * 3 ^ b :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · have h1 : b < 3 ^ b := by
      have h2 : b < 2 ^ b := Nat.lt_two_pow_self
      have h3 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
      omega
    have h2 : 3 ^ b ≤ 2 ^ a * 3 ^ b :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

theorem main_subcase :
    (∀ {n : ℕ} {a : ℕ → ℕ}, HSorted 1 n a → PairwiseSorted n a) ∧
    (∀ {n : ℕ} {gs : List ℕ} {a b : ℕ → ℕ},
      Run n (gs ++ [1]) a b → PairwiseSorted n b) ∧
    IsPratt 12 ∧ Nat.Coprime (2 ^ 5) (3 ^ 4) :=
  ⟨fun ha => pairwise_of_one_sorted ha,
   fun hr => run_append_one_sorted hr,
   pratt_examples.2.2.2.2.2.2.2,
   coprime_pow_two_pow_three 5 4⟩

#print axioms hsorted_mul
#print axioms pairwise_of_one_sorted
#print axioms one_sorted_of_pairwise
#print axioms run_append_one_sorted
#print axioms reverse_not_one_sorted
#print axioms pratt_examples
#print axioms coprime_pow_two_pow_three
#print axioms pratt_exponents_lt
#print axioms main_subcase

end Shellsort
