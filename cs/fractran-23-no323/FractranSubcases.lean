import Mathlib.Tactic

/-!
# fractran-23-no323 — subcases (explicitly non-progress)

The posed target: the Fractran program
`[4/15, 1/6, 21/2, 1331/3, 5/7, 2/11]` started from `n = 2` —
does it ever halt?  Equivalently, from `(x, y) = (1, 2)` iterate
`(x, y) → (3x/2 + 1, y + 2)` if `x` is even and
`(3(x-1)/2 + 2, y - 1)` if `x` is odd; is `y` ever negative?
This is undecided and expected never to halt.  Nothing here
settles that question.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target under any upstream
definitions.  Note `stepX x = 3 * x / 2 + 1` (natural division)
agrees with both branches: for even `x = 2k` it is `3k + 1`, and
for odd `x = 2k + 1` it is `3k + 2 = 3(x-1)/2 + 2`.

Proved here, explicitly non-progress:
* `x` strictly increases and stays positive (`stepX_gt`,
  `orbit_x_ge`);
* the parity of the next term is determined by `x % 4`
  (`stepX_even_iff`);
* `y + t = y₀ + 3 * (number of even terms among the first t)`
  (`orbit_y_add`), so `y` can only go negative if fewer than a
  third of the terms so far are even (`negative_imp_few_evens`);
* run identities: `n` consecutive odd terms give
  `2^n * (xₙ + 1) = 3^n * (x₀ + 1)`, hence `2^n ∣ x₀ + 1`
  (`odd_run_identity`, `odd_run_dvd`); `n` consecutive even
  terms give `2^n * (xₙ + 2) = 3^n * (x₀ + 2)`, hence
  `2^n ∣ x₀ + 2` (`even_run_identity`, `even_run_dvd`).  In
  particular an odd run starting at `x` has length at most
  `log₂ (x + 1)` and an even run at most `log₂ (x + 2)`;
* `y ≥ 0` for the first 10000 steps from `(1, 2)`
  (`y_nonneg_first_10000`, kernel `decide` over the explicit
  checker, disclosed).
-/

namespace FractranSubcases

/-- The `x`-coordinate update, unifying both branches. -/
def stepX (x : Nat) : Nat := 3 * x / 2 + 1

/-- The `y`-coordinate update: `+2` on even `x`, `-1` on odd `x`. -/
def stepY (x : Nat) (y : Int) : Int := if x % 2 = 0 then y + 2 else y - 1

/-- The orbit of `(x, y)` after `n` steps. -/
def orbit : Nat → Nat → Int → Nat × Int
  | 0, x, y => (x, y)
  | n + 1, x, y => orbit n (stepX x) (stepY x y)

/-- The `x`-coordinate after `n` steps, starting from `x`. -/
def xOrbit : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => xOrbit n (stepX x)

/-- Number of even terms among the first `n` `x`-values. -/
def evens : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 0 then 1 else 0) + evens n (stepX x)

/-- Explicit checker: `y` stays nonnegative for `n` steps. -/
def check : Nat → Nat → Int → Bool
  | 0, _, y => (0 <= y)
  | n + 1, x, y => (0 <= y) && check n (stepX x) (stepY x y)

theorem stepX_gt {x : Nat} (hx : 1 ≤ x) : x < stepX x := by
  unfold stepX
  omega

theorem stepX_even_of_even {k : Nat} : stepX (2 * k) = 3 * k + 1 := by
  unfold stepX
  omega

theorem stepX_odd_of_odd {k : Nat} : stepX (2 * k + 1) = 3 * k + 2 := by
  unfold stepX
  omega

/-- The next term is even exactly when `x ≡ 1` or `2 (mod 4)`. -/
theorem stepX_even_iff (x : Nat) :
    stepX x % 2 = 0 ↔ x % 4 = 1 ∨ x % 4 = 2 := by
  unfold stepX
  omega

theorem orbit_x_ge : ∀ (n x : Nat) (y : Int), 1 ≤ x →
    x + n ≤ (orbit n x y).1
  | 0, x, y, _ => by simp [orbit]
  | n + 1, x, y, hx => by
      have h1 : stepX x + n ≤ (orbit n (stepX x) (stepY x y)).1 :=
        orbit_x_ge n (stepX x) (stepY x y) (by
          have := stepX_gt hx; omega)
      have h2 := stepX_gt hx
      show x + (n + 1) ≤ (orbit n (stepX x) (stepY x y)).1
      omega

/-- `y` after `t` steps, in terms of the even-term count. -/
theorem orbit_y_add : ∀ (n x : Nat) (y : Int),
    (orbit n x y).2 + n = y + 3 * (evens n x : Int)
  | 0, x, y => by simp [orbit, evens]
  | n + 1, x, y => by
      have ih := orbit_y_add n (stepX x) (stepY x y)
      show (orbit n (stepX x) (stepY x y)).2 + (n + 1 : Nat) =
        y + 3 * (evens (n + 1) x : Int)
      have hev : evens (n + 1) x =
          (if x % 2 = 0 then 1 else 0) + evens n (stepX x) := rfl
      by_cases h : x % 2 = 0
      · have h1 : stepY x y = y + 2 := by unfold stepY; rw [if_pos h]
        have h2 : evens (n + 1) x = 1 + evens n (stepX x) := by
          rw [hev, if_pos h]
        rw [h1] at ih ⊢
        rw [h2]; push_cast; omega
      · have h1 : stepY x y = y - 1 := by unfold stepY; rw [if_neg h]
        have h2 : evens (n + 1) x = evens n (stepX x) := by
          rw [hev, if_neg h]; simp
        rw [h1] at ih ⊢
        rw [h2]; push_cast; omega

/-- Going negative requires fewer than a third of the terms even. -/
theorem negative_imp_few_evens {n : Nat}
    (h : (orbit n 1 2).2 < 0) : 3 * (evens n 1 : Int) + 2 < n := by
  have h1 := orbit_y_add n 1 2
  omega

theorem two_mul_stepX_add_one_of_odd {x : Nat} (hx : x % 2 = 1) :
    2 * (stepX x + 1) = 3 * (x + 1) := by
  unfold stepX
  omega

theorem two_mul_stepX_add_two_of_even {x : Nat} (hx : x % 2 = 0) :
    2 * (stepX x + 2) = 3 * (x + 2) := by
  unfold stepX
  omega

/-- `n` consecutive odd terms: exact scaling of `x + 1`. -/
theorem odd_run_identity : ∀ (n x : Nat),
    (∀ i, i < n → (xOrbit i x) % 2 = 1) →
    2 ^ n * (xOrbit n x + 1) = 3 ^ n * (x + 1)
  | 0, x, _ => by simp [xOrbit]
  | n + 1, x, h => by
      have hx : x % 2 = 1 := h 0 (by omega)
      have ih := odd_run_identity n (stepX x) (fun i hi => h (i + 1) (by omega))
      have hstep := two_mul_stepX_add_one_of_odd hx
      show 2 ^ (n + 1) * (xOrbit n (stepX x) + 1) = 3 ^ (n + 1) * (x + 1)
      rw [pow_succ, pow_succ]
      linear_combination 2 * ih + 3 ^ n * hstep

/-- `n` consecutive even terms: exact scaling of `x + 2`. -/
theorem even_run_identity : ∀ (n x : Nat),
    (∀ i, i < n → (xOrbit i x) % 2 = 0) →
    2 ^ n * (xOrbit n x + 2) = 3 ^ n * (x + 2)
  | 0, x, _ => by simp [xOrbit]
  | n + 1, x, h => by
      have hx : x % 2 = 0 := h 0 (by omega)
      have ih := even_run_identity n (stepX x) (fun i hi => h (i + 1) (by omega))
      have hstep := two_mul_stepX_add_two_of_even hx
      show 2 ^ (n + 1) * (xOrbit n (stepX x) + 2) = 3 ^ (n + 1) * (x + 2)
      rw [pow_succ, pow_succ]
      linear_combination 2 * ih + 3 ^ n * hstep

/-- An odd run of length `n` starting at `x` forces `2^n ∣ x + 1`. -/
theorem odd_run_dvd {n x : Nat}
    (h : ∀ i, i < n → (xOrbit i x) % 2 = 1) : 2 ^ n ∣ x + 1 := by
  have hid := odd_run_identity n x h
  have hdvd : 2 ^ n ∣ 3 ^ n * (x + 1) := ⟨xOrbit n x + 1, hid.symm⟩
  have hcop : Nat.Coprime (2 ^ n) (3 ^ n) :=
    Nat.Coprime.pow n n (by decide)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- An even run of length `n` starting at `x` forces `2^n ∣ x + 2`. -/
theorem even_run_dvd {n x : Nat}
    (h : ∀ i, i < n → (xOrbit i x) % 2 = 0) : 2 ^ n ∣ x + 2 := by
  have hid := even_run_identity n x h
  have hdvd : 2 ^ n ∣ 3 ^ n * (x + 2) := ⟨xOrbit n x + 2, hid.symm⟩
  have hcop : Nat.Coprime (2 ^ n) (3 ^ n) :=
    Nat.Coprime.pow n n (by decide)
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem check_sound : ∀ (n x : Nat) (y : Int), check n x y = true →
    ∀ i, i ≤ n → 0 ≤ (orbit i x y).2
  | 0, x, y, h, i, hi => by
      interval_cases i
      simpa [check, orbit] using h
  | n + 1, x, y, h, i, hi => by
      have h' : (0 <= y) = true ∧ check n (stepX x) (stepY x y) = true := by
        simpa [check] using h
      match i with
      | 0 => simpa [orbit] using h'.1
      | j + 1 =>
          have hj : j ≤ n := by omega
          exact check_sound n (stepX x) (stepY x y) h'.2 j hj

/-- Kernel-checked finite segment (disclosed): the checker
accepts the first 10000 steps from `(1, 2)`. -/
theorem check_10000 : check 10000 1 2 = true := by decide +kernel

/-- Hence `y ≥ 0` for the first 10000 steps from `(1, 2)`. -/
theorem y_nonneg_first_10000 :
    ∀ i, i ≤ 10000 → 0 ≤ (orbit i 1 2).2 :=
  check_sound 10000 1 2 check_10000

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ i, i ≤ 10000 → 0 ≤ (orbit i 1 2).2) ∧
    (∀ n, (orbit n 1 2).2 < 0 → 3 * (evens n 1 : Int) + 2 < n) ∧
    (∀ n x : Nat, (∀ i, i < n → (xOrbit i x) % 2 = 1) → 2 ^ n ∣ x + 1) ∧
    (∀ n x : Nat, (∀ i, i < n → (xOrbit i x) % 2 = 0) → 2 ^ n ∣ x + 2) :=
  ⟨y_nonneg_first_10000, fun _ h => negative_imp_few_evens h,
   fun _ _ h => odd_run_dvd h, fun _ _ h => even_run_dvd h⟩

#print axioms stepX_even_iff
#print axioms orbit_x_ge
#print axioms orbit_y_add
#print axioms negative_imp_few_evens
#print axioms odd_run_identity
#print axioms even_run_identity
#print axioms odd_run_dvd
#print axioms even_run_dvd
#print axioms check_10000
#print axioms y_nonneg_first_10000
#print axioms main_subcase

end FractranSubcases
