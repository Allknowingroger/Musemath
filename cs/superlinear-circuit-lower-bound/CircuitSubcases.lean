import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

/-!
Non-progress subcases for `superlinear-circuit-lower-bound`
(superlinear circuit lower bound for a polynomial-time function;
catalogue known: no superlinear bound known, best explicit `B₂`
lower bound `3.1n - o(n)`, claimed `4n - O(log n)` unrefereed).

Own explicit definitions only: Boolean functions on `n` variables,
circuit descriptions as `s` gates each choosing one of three types
and two input wires among `n + s` wires, the counting (Shannon)
shadow that few descriptions cannot cover all functions, restriction
and depth/size counting shadows, and the arithmetic gap between the
known linear constants and any superlinear bound.  The posed target
is untouched: no explicit function, polynomial-time or otherwise, is
shown to need superlinear size, and no gate-elimination argument is
formalised.  Counting gives hardness only for most functions, which
is exactly what does not settle the explicit question.
-/

namespace CircuitSubcases

/-- Boolean functions on `n` variables. -/
abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool

/-- A circuit description with `s` gates over `n` inputs: each gate
chooses one of three types and two input wires among the `n + s`
input/gate wires.  This generously overcounts real circuits, which
only strengthens the counting shadow. -/
abbrev Description (n s : ℕ) := Fin s → (Fin 3 × Fin (n + s) × Fin (n + s))

theorem card_boolFn (n : ℕ) : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
  simp [BoolFn]

theorem card_description (n s : ℕ) :
    Fintype.card (Description n s) = (3 * (n + s) ^ 2) ^ s := by
  simp only [Description, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin]
  congr 1
  ring

/-- Counting shadow: if descriptions are fewer than functions, some
function has no description of size `s` (Shannon bound shadow; the
function found is not explicit). -/
theorem exists_not_described {n s : ℕ}
    (h : (3 * (n + s) ^ 2) ^ s < 2 ^ (2 ^ n))
    (eval : Description n s → BoolFn n) :
    ∃ f : BoolFn n, ∀ d, eval d ≠ f := by
  by_contra hcon
  push Not at hcon
  have hsurj : Function.Surjective eval := fun f => by
    obtain ⟨d, hd⟩ := hcon f
    exact ⟨d, hd⟩
  have hcard := Fintype.card_le_of_surjective eval hsurj
  rw [card_boolFn, card_description] at hcard
  omega

/-- Contrapositive: describing every function forces the description
count to reach the function count. -/
theorem le_of_describes_all {n s : ℕ} (eval : Description n s → BoolFn n)
    (h : Function.Surjective eval) :
    2 ^ (2 ^ n) ≤ (3 * (n + s) ^ 2) ^ s := by
  have hcard := Fintype.card_le_of_surjective eval h
  rwa [card_boolFn, card_description] at hcard

/-- There are `2^n` input assignments. -/
theorem card_inputs (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- With no gates there is exactly one (empty) description, so for
`n ≥ 1` some function already needs a gate. -/
theorem card_description_zero (n : ℕ) :
    Fintype.card (Description n 0) = 1 := by
  simp

theorem exists_needs_gate {n : ℕ} (_hn : 1 ≤ n)
    (eval : Description n 0 → BoolFn n) :
    ∃ f : BoolFn n, ∀ d, eval d ≠ f := by
  apply exists_not_described _ eval
  simp

/-- Restriction shadow: fixing one input leaves a function on the
remaining variables; distinct restrictions of one function agree
where the fixed coordinate is irrelevant. -/
def restrict {n : ℕ} (f : BoolFn (n + 1)) (b : Bool) : BoolFn n :=
  fun x => f (Fin.cons b x)

theorem restrict_apply {n : ℕ} (f : BoolFn (n + 1)) (b : Bool)
    (x : Fin n → Bool) : restrict f b x = f (Fin.cons b x) := rfl

/-- A function independent of the first coordinate has equal
restrictions: restriction can only help a lower-bound proof when the
function genuinely depends on the variable. -/
theorem restrict_eq_of_indep {n : ℕ} (f : BoolFn (n + 1))
    (h : ∀ b x, f (Fin.cons b x) = f (Fin.cons false x)) :
    restrict f true = restrict f false := by
  funext x
  exact h true x

/-- Depth/size shadow: leaf capacity `2^d` is strictly monotone in
depth `d`, so size and depth bounds are different resources. -/
theorem pow_two_strictMono : StrictMono fun d : ℕ => 2 ^ d :=
  fun a b hab => Nat.pow_lt_pow_right (by norm_num) hab

/-- The known linear constants sit strictly below any superlinear
scale eventually: `4n < n^2` once `n > 4`, and `31n < 40n` (the
`3.1n` versus `4n` catalogue constants, scaled by ten). -/
theorem linear_lt_quadratic {n : ℕ} (hn : 4 < n) : 4 * n < n ^ 2 := by
  nlinarith

theorem constants_lt {n : ℕ} (hn : 0 < n) : 31 * n < 40 * n := by
  omega

theorem four_mul_lt_of_superlinear {n : ℕ} (hn : 4 < n) :
    4 * n < n * n := by
  nlinarith

/-- Gate-elimination scale shadow: if each of `n` restrictions kills
at most `k` gates and the restricted circuit is empty, the original
size is at most `k * n` — linear, never superlinear.  This is the
arithmetic reason gate elimination alone has not broken linearity. -/
theorem size_le_of_elimination {s k n : ℕ} (h : s ≤ k * n)
    (hn : 4 * k < n) : s < n ^ 2 := by
  nlinarith [Nat.mul_le_mul_right n h]

theorem elimination_not_superlinear {k n : ℕ} (hk : 0 < k)
    (hn : 4 * k < n) : k * n < n ^ 2 := by
  nlinarith

/-- Parity of a list flips when a `true` is prepended: the simplest
explicit function whose small-size behaviour is fully understood,
included as a sanity anchor, not as progress. -/
def parity : List Bool → Bool
  | [] => false
  | b :: bs => xor b (parity bs)

theorem parity_nil : parity [] = false := rfl

theorem parity_cons_true (bs : List Bool) :
    parity (true :: bs) = !(parity bs) := by
  simp [parity]

theorem parity_cons_false (bs : List Bool) :
    parity (false :: bs) = parity bs := by
  simp [parity]

/-- AND of a list is true exactly when every entry is true: an
explicit function with a linear-size tree, again only an anchor. -/
def allTrue : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrue bs

theorem allTrue_eq_true_iff (bs : List Bool) :
    allTrue bs = true ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [allTrue]
  | cons b bs ih =>
      simp [allTrue, ih, and_comm]

theorem main_subcase (n : ℕ) (hn : 4 < n) :
    Fintype.card (BoolFn n) = 2 ^ (2 ^ n) ∧ 4 * n < n ^ 2 ∧
      31 * n < 40 * n := by
  exact ⟨card_boolFn n, linear_lt_quadratic hn, constants_lt (by omega)⟩

#print axioms card_boolFn
#print axioms card_description
#print axioms exists_not_described
#print axioms le_of_describes_all
#print axioms restrict_eq_of_indep
#print axioms pow_two_strictMono
#print axioms linear_lt_quadratic
#print axioms constants_lt
#print axioms parity_cons_true
#print axioms allTrue_eq_true_iff
#print axioms main_subcase

end CircuitSubcases
