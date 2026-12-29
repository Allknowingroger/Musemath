import Mathlib.Tactic

/-!
# pure-dejean-words-all — subcases (explicitly non-progress)

Stated problem: a cleaner form of Dejean's theorem.  The extracted
statement was a placeholder skeleton (withheld), so this file uses
its own explicit definitions.  A word `w` of length `n` *avoids
exponent above `a / b`* when every factor of length `l` with a
period `p > 0` satisfies `b * l ≤ a * p`, i.e. its repetition
exponent `l / p` is at most `a / b`.  The Dejean thresholds are
`2` for two letters, `7 / 4` for three, `7 / 5` for four and
`k / (k - 1)` for `k ≥ 5` letters.  This is **not** claimed as a
proof of the posed target under upstream definitions; the general
theorem is untouched.

Genuine attempt (double thinking time): backtracking/greedy search
for long threshold-avoiding words and exact canonical counts
(side probes, not formalised except the explicit examples below).
Randomised greedy
extension got stuck at lengths 67 (binary, exponent at most 2),
183 (ternary, 7 / 4), 84 (quaternary, 7 / 5) over 500 restarts,
while randomised backtracking reached length 500 in all three
cases (1042, 1965 and 1245 nodes); 5- and 6-letter greedy reached
length 500 at exponents 5 / 4 and 6 / 5.  Canonical counts:
ternary 7 / 4 to length 18 end `..., 113, 148, 190`; quaternary
7 / 5 to length 16 end `..., 25, 27, 29`.  Below threshold the
search trees are finite: exhaustive canonical DFS gives maximum
lengths 3 (binary, 7 / 4), 37 (ternary, 5 / 3) and 114
(quaternary, 4 / 3).  One earlier combined search run timed out
at 280 seconds with buffered output lost and was rerun in smaller
pieces; its results are not used.  No morphism or general
construction was found, so no cleaner form is claimed.

Proved subcases, explicitly non-progress: monotonicity in the
exponent bound and in length; factors of avoiding words avoid;
periods add and multiply; below exponent `2` there are no equal
adjacent letters and every periodic factor has length `< 2 * p`;
no binary word of length `4` avoids exponent above `7 / 4`
(and length `3` is attainable, so that bound is sharp); explicit
ternary and quaternary words avoiding exponent above `7 / 4` and
`7 / 5` respectively.
-/

/-- `w` has period `p` on the factor starting at `i` of length `l`. -/
def HasPeriodAt {α : Type*} (w : ℕ → α) (i l p : ℕ) : Prop :=
  ∀ j, j + p < l → w (i + j) = w (i + j + p)

/-- `w` of length `n` avoids repetition exponent above `a / b`. -/
def Avoids {α : Type*} (a b n : ℕ) (w : ℕ → α) : Prop :=
  ∀ i l p, i + l ≤ n → 0 < p → HasPeriodAt w i l p → b * l ≤ a * p

theorem avoids_of_le_left {α : Type*} {a a' b n : ℕ} {w : ℕ → α}
    (ha : a ≤ a') (h : Avoids a b n w) : Avoids a' b n w := by
  intro i l p hi hp hper
  exact le_trans (h i l p hi hp hper) (Nat.mul_le_mul_right p ha)

theorem avoids_prefix {α : Type*} {a b m n : ℕ} {w : ℕ → α}
    (hm : m ≤ n) (h : Avoids a b n w) : Avoids a b m w := by
  intro i l p hi hp hper
  exact h i l p (le_trans hi hm) hp hper

theorem avoids_shift {α : Type*} {a b i n : ℕ} {w : ℕ → α}
    (h : Avoids a b (i + n) w) : Avoids a b n (fun j => w (i + j)) := by
  intro i' l p hi hp hper
  refine h (i + i') l p (by omega) hp (fun j hj => ?_)
  have := hper j hj
  simp only [] at this
  convert this using 2 <;> omega

theorem hasPeriodAt_add {α : Type*} {w : ℕ → α} {i l p q : ℕ}
    (hp : HasPeriodAt w i l p) (hq : HasPeriodAt w i l q) :
    HasPeriodAt w i l (p + q) := by
  intro j hj
  have h1 : w (i + j) = w (i + j + p) := hp j (by omega)
  have h2 : w (i + (j + p)) = w (i + (j + p) + q) := hq (j + p) (by omega)
  rw [h1]
  convert h2 using 2 <;> omega

theorem hasPeriodAt_mul {α : Type*} {w : ℕ → α} {i l p : ℕ}
    (hp : HasPeriodAt w i l p) : ∀ k, HasPeriodAt w i l (k * p) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp
  | succ k ih =>
    have := hasPeriodAt_add ih hp
    simpa [Nat.succ_mul] using this

theorem ne_of_adjacent {α : Type*} {a b n i : ℕ} {w : ℕ → α}
    (hab : a < 2 * b) (h : Avoids a b n w) (hi : i + 2 ≤ n) :
    w i ≠ w (i + 1) := by
  intro heq
  have hle := h i 2 1 hi (by norm_num) (by
    intro j hj
    have hj' : j < 1 := by omega
    interval_cases j
    simpa using heq)
  omega

theorem length_lt_two_mul_period {α : Type*} {a b n i l p : ℕ} {w : ℕ → α}
    (hab : a < 2 * b) (_hb : 0 < b) (h : Avoids a b n w)
    (hi : i + l ≤ n) (hp : 0 < p) (hper : HasPeriodAt w i l p) :
    l < 2 * p := by
  have hle := h i l p hi hp hper
  by_contra hcon
  push Not at hcon
  have h1 : b * (2 * p) ≤ b * l := Nat.mul_le_mul_left b hcon
  have h2 : a * p < (2 * b) * p := (Nat.mul_lt_mul_right hp).mpr hab
  have h3 : (2 * b) * p = b * (2 * p) := by ring
  omega

/-- A bounded form of `Avoids`, decidable for concrete words. -/
theorem avoids_of_bounded {α : Type*} {a b n : ℕ} {w : ℕ → α}
    (hba : b ≤ a)
    (h : ∀ i : Fin (n + 1), ∀ l : Fin (n + 1), ∀ p : Fin (n + 1),
      i.val + l.val ≤ n → 0 < p.val →
      (∀ j : Fin (n + 1), j.val < l.val → j.val + p.val < l.val →
        w (i.val + j.val) = w (i.val + j.val + p.val)) →
      b * l.val ≤ a * p.val) :
    Avoids a b n w := by
  intro i l p hi hp hper
  by_cases hpn : p < n + 1
  · exact h ⟨i, by omega⟩ ⟨l, by omega⟩ ⟨p, hpn⟩ hi hp
      (fun j _ hj => hper j.val hj)
  · have h1 : b * l ≤ b * p :=
      Nat.mul_le_mul_left b (by omega)
    have h2 : b * p ≤ a * p := Nat.mul_le_mul_right p hba
    omega

theorem fin_two_eq_of_ne_ne {x y z : Fin 2} (h1 : x ≠ y) (h2 : y ≠ z) :
    z = x := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

theorem not_avoids_binary_four {w : ℕ → Fin 2} :
    ¬ Avoids 7 4 4 w := by
  intro h
  have h01 : w 0 ≠ w 1 := ne_of_adjacent (by norm_num) h (by norm_num)
  have h12 : w 1 ≠ w 2 := by
    have := ne_of_adjacent (a := 7) (b := 4) (n := 4) (i := 1)
      (by norm_num) h (by norm_num)
    simpa using this
  have h23 : w 2 ≠ w 3 := by
    have := ne_of_adjacent (a := 7) (b := 4) (n := 4) (i := 2)
      (by norm_num) h (by norm_num)
    simpa using this
  have h20 : w 2 = w 0 := fin_two_eq_of_ne_ne h01 h12
  have h31 : w 3 = w 1 := fin_two_eq_of_ne_ne h12 h23
  have hle := h 0 4 2 (by norm_num) (by norm_num) (by
    intro j hj
    have hj' : j < 2 := by omega
    interval_cases j
    · simpa using h20.symm
    · simpa using h31.symm)
  norm_num at hle

theorem avoids_binary_three :
    Avoids 7 4 3 (fun i => if i = 1 then (1 : Fin 2) else 0) := by
  apply avoids_of_bounded (by norm_num)
  decide +kernel

theorem example_ternary :
    Avoids 7 4 21
      (fun i => ([1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2] : List (Fin 3)).getD i 0) := by
  apply avoids_of_bounded (by norm_num)
  decide +kernel

theorem example_quaternary :
    Avoids 7 5 21
      (fun i => ([3,2,1,3,0,1,2,0,3,2,1,0,2,3,1,2,0,1,3,0,2] : List (Fin 4)).getD i 0) := by
  apply avoids_of_bounded (by norm_num)
  decide +kernel

theorem main_subcase :
    (∀ w : ℕ → Fin 2, ¬ Avoids 7 4 4 w) ∧
    Avoids 7 4 3 (fun i => if i = 1 then (1 : Fin 2) else 0) ∧
    Avoids 7 4 21
      (fun i => ([1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2] : List (Fin 3)).getD i 0) ∧
    Avoids 7 5 21
      (fun i => ([3,2,1,3,0,1,2,0,3,2,1,0,2,3,1,2,0,1,3,0,2] : List (Fin 4)).getD i 0) :=
  ⟨fun _ => not_avoids_binary_four, avoids_binary_three,
    example_ternary, example_quaternary⟩

#print axioms avoids_of_le_left
#print axioms avoids_prefix
#print axioms avoids_shift
#print axioms hasPeriodAt_add
#print axioms hasPeriodAt_mul
#print axioms ne_of_adjacent
#print axioms length_lt_two_mul_period
#print axioms avoids_of_bounded
#print axioms not_avoids_binary_four
#print axioms avoids_binary_three
#print axioms example_ternary
#print axioms example_quaternary
#print axioms main_subcase
