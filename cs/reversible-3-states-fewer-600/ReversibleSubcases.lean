import Mathlib.Tactic

/-!
# Universal reversible machine, 3 states, fewer than 600 symbols — subcases

Stated problem: a universal reversible machine with 3 states and fewer
than 600 symbols (known: 600 symbols).  This file uses its own explicit
definitions and is **not** claimed as a proof of the posed target: no
universal machine, no construction below 600 symbols, and no lower
bound is given.

What is proved is the elementary landscape.  A reversible step is
modelled as a partial step function that is backward deterministic:
two configurations with the same defined successor are equal.  That
property lifts to every number of steps, so distinct configurations
never merge after the same number of steps, and a configuration that
returns to itself after `n` steps does so after every multiple of `n`.
On the encoding side, an injective binary block encoding of `s`
symbols in blocks of `b` bits forces `s ≤ 2 ^ b`; in particular 600
symbols do not fit in 9-bit blocks (`2 ^ 9 = 512 < 600 ≤ 1024 =
2 ^ 10`), and 3 states do not fit in 1 bit.  A 3-state machine on `s`
symbols has exactly `3 * s` state–symbol keys, fewer than the 1800
keys at 600 symbols exactly when `s < 600`.

Genuine attempt (side probes, not formalised, rev102_search.py):
partial-injective transition tables for 3 states already number about
`10 ^ 6150` at 599 symbols (necessary injectivity only), so counting
does not obstruct a smaller machine.  Random partial-injective tables
on ring tapes still merge distinct configurations (2196 sampled
merges at 2 symbols, tape length 6), so table injectivity alone is
not configuration-level reversibility.  Block-encoding 600 symbols
needs 10-bit blocks, and carrying the block position in the finite
control alone would need at least `3 * 10 = 30` control situations,
far more than 3 states.  No universal machine, no construction below
600 symbols, and no lower bound was found.

Disclosure: the all-of-GitHub exact-ID search returned one open
upstream review-issue title for this problem, which was seen; no body
was read and nothing from it was used or copied.  The work below is
independent generic subcase material, Musemath-only.
-/

namespace ReversibleSubcases

/-- A partial step function is reversible when it is backward
deterministic: configurations with the same defined successor agree. -/
def Reversible {α : Type*} (f : α → Option α) : Prop :=
  ∀ x y a, f x = some a → f y = some a → x = y

/-- Iterate a partial step function `n` times. -/
def iter {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (iter f n x).bind f

theorem eq_of_step_eq_some {α : Type*} {f : α → Option α}
    (hf : Reversible f) {x y a : α} (hx : f x = some a)
    (hy : f y = some a) : x = y :=
  hf x y a hx hy

theorem iter_succ {α : Type*} (f : α → Option α) (n : ℕ) (x : α) :
    iter f (n + 1) x = (iter f n x).bind f := rfl

/-- Backward determinism lifts to every number of steps: distinct
configurations never merge after the same number of steps. -/
theorem eq_of_iter_eq_some {α : Type*} {f : α → Option α}
    (hf : Reversible f) : ∀ (n : ℕ) {x y a : α},
    iter f n x = some a → iter f n y = some a → x = y := by
  intro n
  induction n with
  | zero =>
      intro x y a hx hy
      simp only [iter, Option.some.injEq] at hx hy
      rw [hx, hy]
  | succ n ih =>
      intro x y a hx hy
      rw [iter_succ] at hx hy
      obtain ⟨b, hb, hfb⟩ : ∃ b, iter f n x = some b ∧ f b = some a := by
        cases h' : iter f n x with
        | none => simp [h'] at hx
        | some b => exact ⟨b, rfl, by simpa [h'] using hx⟩
      obtain ⟨c, hc, hfc⟩ : ∃ c, iter f n y = some c ∧ f c = some a := by
        cases h' : iter f n y with
        | none => simp [h'] at hy
        | some c => exact ⟨c, rfl, by simpa [h'] using hy⟩
      have hbc : b = c := hf b c a hfb hfc
      subst hbc
      exact ih hb hc

/-- Iterating `m + n` steps is iterating `m` steps then `n` more. -/
theorem iter_add {α : Type*} (f : α → Option α) :
    ∀ (m n : ℕ) (x : α), iter f (m + n) x = (iter f m x).bind (iter f n) := by
  intro m n
  induction n with
  | zero => intro x; simp [iter]
  | succ n ih =>
      intro x
      have h : m + (n + 1) = (m + n) + 1 := by omega
      rw [h, iter_succ, ih x, Option.bind_assoc]
      congr 1

/-- A configuration returning to itself after `n` steps returns after
every multiple of `n` steps: reversible orbits are periodic. -/
theorem iter_mul_of_iter_eq_self {α : Type*} {f : α → Option α}
    {n : ℕ} {x : α} (h : iter f n x = some x) :
    ∀ k : ℕ, iter f (k * n) x = some x := by
  intro k
  induction k with
  | zero => simp [iter]
  | succ k ih =>
      have hmul : (k + 1) * n = k * n + n := by ring
      rw [hmul, iter_add, ih]
      simpa using h

/-- An injective binary block encoding of `s` symbols in `b`-bit
blocks forces `s ≤ 2 ^ b`. -/
theorem card_le_pow_of_injective_encode {s b : ℕ}
    {e : Fin s → (Fin b → Bool)} (he : Function.Injective e) :
    s ≤ 2 ^ b := by
  have h := Fintype.card_le_of_injective e he
  simp [Fintype.card_pi] at h
  exact h

/-- 600 symbols do not fit injectively in 9-bit blocks. -/
theorem not_injective_encode_600_9 :
    ¬ ∃ e : Fin 600 → (Fin 9 → Bool), Function.Injective e := by
  rintro ⟨e, he⟩
  have h := card_le_pow_of_injective_encode he
  norm_num at h

/-- 599 symbols do not fit injectively in 9-bit blocks either: any
symbol count above 512 needs at least 10-bit blocks. -/
theorem not_injective_encode_of_512_lt {s : ℕ} (hs : 512 < s) :
    ¬ ∃ e : Fin s → (Fin 9 → Bool), Function.Injective e := by
  rintro ⟨e, he⟩
  have h := card_le_pow_of_injective_encode he
  norm_num at h
  omega

/-- 3 states do not fit injectively in 1 bit. -/
theorem not_injective_encode_3_1 :
    ¬ ∃ e : Fin 3 → (Fin 1 → Bool), Function.Injective e := by
  rintro ⟨e, he⟩
  have h := card_le_pow_of_injective_encode he
  norm_num at h

/-- A 3-state machine on `s` symbols has exactly `3 * s`
state–symbol keys. -/
theorem card_keys (s : ℕ) : Fintype.card (Fin 3 × Fin s) = 3 * s := by
  simp

/-- Fewer than 600 symbols means fewer than the 1800 keys of the
known 600-symbol machine. -/
theorem keys_lt_1800 {s : ℕ} (hs : s < 600) : 3 * s < 1800 := by
  omega

/-- The 600-symbol key count itself. -/
theorem keys_600 : 3 * 600 = 1800 := rfl

theorem main_subcase :
    (∀ {α : Type*} {f : α → Option α}, Reversible f →
      ∀ (n : ℕ) {x y a : α}, iter f n x = some a →
        iter f n y = some a → x = y) ∧
    (¬ ∃ e : Fin 600 → (Fin 9 → Bool), Function.Injective e) ∧
    (∀ s : ℕ, s < 600 → 3 * s < 1800) :=
  ⟨fun hf => eq_of_iter_eq_some hf, not_injective_encode_600_9,
    fun _ hs => keys_lt_1800 hs⟩

#print axioms eq_of_iter_eq_some
#print axioms iter_add
#print axioms iter_mul_of_iter_eq_self
#print axioms card_le_pow_of_injective_encode
#print axioms not_injective_encode_600_9
#print axioms not_injective_encode_of_512_lt
#print axioms not_injective_encode_3_1
#print axioms card_keys
#print axioms keys_lt_1800
#print axioms main_subcase

end ReversibleSubcases
