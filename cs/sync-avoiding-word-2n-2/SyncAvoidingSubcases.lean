import Mathlib.Tactic

/-!
# sync-avoiding-word-2n-2 — subcases (explicitly non-progress)

Stated problem: a complete deterministic automaton with
`n ≥ 2` states, strongly connected and synchronizing
(some word sends all states to one state); for every
state `q` there is a word `w` that no state sends to
`q`; is there always such a word of length at most
`2 * n - 2`?  The desk statement signature is

  `∀ (n k : ℕ) (δ : Aut n k), 2 ≤ n → Strong δ →
    (∃ w, Reset δ w) → ∀ q, ∃ w : List (Fin k),
    w.length ≤ 2 * n - 2 ∧ ∀ p, act δ w p ≠ q`

but the definitions `Aut`, `Strong`, `Reset`, `act`
were not in the extracted statement, so this file uses
its own explicit definitions below (automaton = a
letter-indexed family of state maps; words act left to
right; strong = every state reaches every state;
reset = constant action) and is **not** claimed as a
proof of the posed target under the upstream
definitions.

Genuine attempt: the general `2 * n - 2` bound is open
(known upper bounds are quadratic); random sampling
for `n = 3..6` found worst avoiding lengths `4, 6, 7,
8` against bounds `4, 6, 8, 10`, and an exhaustive
subset check for `n = 3` (only 19 letter functions can
occur if some state has no avoiding word of length
`≤ 4`, since every letter's image must contain that
state; all `2^19` subsets checked in C, no
counterexample) — that computation is a side probe,
not formalised here.

Proved subcases, explicitly non-progress:

* `avoiding_le_reset_add_one`: for every `n k`, a
  strongly connected synchronizing automaton has, for
  every state `q` with another state present, an
  avoiding word of length at most
  `(reset word length) + 1`;
* `avoiding_of_reset_le`: hence a reset word of length
  at most `2 * n - 3` gives the posed `2 * n - 2`
  avoiding bound;
* `main_two`: the full posed bound for `n = 2`, every
  alphabet size `k`: avoiding word of length at most
  `2 * 2 - 2 = 2`.

The general bound for `n ≥ 3` is untouched.
No `sorry`/`native_decide` (words in comment only).
-/

namespace SyncAvoiding

/-- An automaton: `k` letters, each a map on `n` states. -/
def Aut (n k : ℕ) := Fin k → Fin n → Fin n

/-- Action of a word, applied left to right. -/
def act {n k : ℕ} (δ : Aut n k) : List (Fin k) → Fin n → Fin n
  | [], p => p
  | a :: w, p => act δ w (δ a p)

/-- Strongly connected: every state reaches every state. -/
def Strong {n k : ℕ} (δ : Aut n k) : Prop :=
  ∀ p q, ∃ w, act δ w p = q

/-- A reset word acts constantly. -/
def Reset {n k : ℕ} (δ : Aut n k) (w : List (Fin k)) : Prop :=
  ∃ s, ∀ p, act δ w p = s

theorem act_append_singleton {n k : ℕ} (δ : Aut n k)
    (w : List (Fin k)) (b : Fin k) (p : Fin n) :
    act δ (w ++ [b]) p = δ b (act δ w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (p := δ a p)

/-- If a word moves `q`, some letter in it moves `q`
directly: look at the first step that leaves `q`. -/
theorem exists_letter_ne {n k : ℕ} (δ : Aut n k) :
    ∀ (u : List (Fin k)) (q : Fin n), act δ u q ≠ q →
      ∃ b, δ b q ≠ q := by
  intro u
  induction u with
  | nil => intro q h; exact absurd rfl h
  | cons a u ih =>
      intro q h
      by_cases ha : δ a q = q
      · apply ih q
        have : act δ (a :: u) q = act δ u q := by
          show act δ u (δ a q) = act δ u q
          rw [ha]
        rw [this] at h
        exact h
      · exact ⟨a, ha⟩

/-- General bound: an avoiding word of length at most
one more than any reset word. -/
theorem avoiding_le_reset_add_one {n k : ℕ} (δ : Aut n k)
    (hstrong : Strong δ) {w₀ : List (Fin k)}
    (hreset : Reset δ w₀) (q : Fin n) (hr : ∃ r, r ≠ q) :
    ∃ w : List (Fin k), w.length ≤ w₀.length + 1 ∧
      ∀ p, act δ w p ≠ q := by
  obtain ⟨s, hs⟩ := hreset
  by_cases hsq : s = q
  · obtain ⟨r, hrq⟩ := hr
    obtain ⟨u, hu⟩ := hstrong q r
    have hmove : act δ u q ≠ q := by rw [hu]; exact hrq
    obtain ⟨b, hb⟩ := exists_letter_ne δ u q hmove
    refine ⟨w₀ ++ [b], by simp, fun p => ?_⟩
    rw [act_append_singleton, hs p, hsq]
    exact hb
  · exact ⟨w₀, by omega, fun p => by rw [hs p]; exact hsq⟩

/-- Conditional form of the posed bound: a reset word
of length at most `2 * n - 3` suffices. -/
theorem avoiding_of_reset_le {n k : ℕ} (δ : Aut n k)
    (hstrong : Strong δ) {w₀ : List (Fin k)}
    (hreset : Reset δ w₀) (hlen : w₀.length + 1 ≤ 2 * n - 2)
    (q : Fin n) (hr : ∃ r, r ≠ q) :
    ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧
      ∀ p, act δ w p ≠ q := by
  obtain ⟨w, hwlen, hw⟩ :=
    avoiding_le_reset_add_one δ hstrong hreset q hr
  exact ⟨w, le_trans hwlen hlen, hw⟩

/-- If every letter is injective, every word acts
injectively. -/
theorem act_injective {n k : ℕ} (δ : Aut n k)
    (hinj : ∀ a, Function.Injective (δ a)) :
    ∀ w : List (Fin k), Function.Injective (act δ w) := by
  intro w
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih =>
      intro x y h
      have h' : act δ w (δ a x) = act δ w (δ a y) := h
      exact hinj a (ih h')

/-- Full posed bound for `n = 2`, every alphabet size. -/
theorem main_two {k : ℕ} (δ : Aut 2 k) (hstrong : Strong δ)
    (hreset : ∃ w, Reset δ w) (q : Fin 2) :
    ∃ w : List (Fin k), w.length ≤ 2 * 2 - 2 ∧
      ∀ p, act δ w p ≠ q := by
  by_cases hletter : ∃ a, ¬ Function.Injective (δ a)
  · obtain ⟨a, ha⟩ := hletter
    -- A non-injective letter on two states is constant.
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp ha
    have hconst : ∀ p, δ a p = δ a 0 := by
      have h01 : δ a 1 = δ a 0 := by
        fin_cases x <;> fin_cases y <;> simp_all
      intro p
      fin_cases p
      · rfl
      · exact h01
    by_cases hc : δ a 0 = q
    · obtain ⟨r, hrq⟩ := exists_ne q
      obtain ⟨u, hu⟩ := hstrong q r
      have hmove : act δ u q ≠ q := by rw [hu]; exact hrq
      obtain ⟨b, hb⟩ := exists_letter_ne δ u q hmove
      refine ⟨[a, b], by norm_num, fun p => ?_⟩
      show δ b (δ a p) ≠ q
      rw [hconst p, hc]
      exact hb
    · exact ⟨[a], by norm_num, fun p => by
        show δ a p ≠ q
        rw [hconst p]
        exact hc⟩
  · -- All letters injective: no reset word on two states.
    push Not at hletter
    obtain ⟨w₀, s, hs⟩ := hreset
    have hinj := act_injective δ hletter w₀
    have h01 : (0 : Fin 2) = 1 := hinj (by rw [hs 0, hs 1])
    exact absurd h01 (by decide)

#print axioms avoiding_le_reset_add_one
#print axioms avoiding_of_reset_le
#print axioms main_two

end SyncAvoiding
