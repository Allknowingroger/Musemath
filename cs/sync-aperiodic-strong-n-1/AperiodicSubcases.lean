import Mathlib.Tactic

/-!
# sync-aperiodic-strong-n-1 — subcases (explicitly non-progress)

Stated problem: an automaton is aperiodic if for every
word `w` there is `m` such that `w^m` and `w^(m+1)` act
in the same way. Does every strongly connected aperiodic
automaton with `n` states have a reset word of length at
most `n - 1`? Known upper bound `floor(n(n+1)/6)`; no
example above `n - 1` is known.

The upstream definitions were not in the extracted
statement, so this file uses its own explicit definitions
below (automaton = a letter-indexed family of state maps;
words act left to right; strong = every state reaches
every state; aperiodic = for every word `w` some power
`w^m` acts exactly as `w^(m+1)`; reset = constant action)
and is **not** claimed as a proof of the posed target
under the upstream definitions.

Genuine attempt: random strongly connected aperiodic
automata (2–4 letters, exact semigroup aperiodicity
check) for `n = 3, 4, 5` found maximum reset lengths
`2, 3, 3` against bounds `2, 3, 4` — no counterexample;
that computation is a side probe, not formalised here.
The general bound for `n ≥ 3` is untouched.

Proved subcases, explicitly non-progress:

* `bijective_word_eq_id`: in an aperiodic automaton, any
  word acting bijectively acts as the identity (in
  particular every permutation letter is the identity);
* `main_two`: the full posed bound for `n = 2`, every
  alphabet size `k`: a reset word of length at most
  `2 - 1 = 1`;
* `main_one`: the bound for `n = 1` (empty word).

No `sorry`/`native_decide` (words in comment only).
-/

namespace SyncAperiodic

/-- An automaton: `k` letters, each a map on `n` states. -/
def Aut (n k : ℕ) := Fin k → Fin n → Fin n

/-- Action of a word, applied left to right. -/
def act {n k : ℕ} (δ : Aut n k) : List (Fin k) → Fin n → Fin n
  | [], p => p
  | a :: w, p => act δ w (δ a p)

/-- Strongly connected: every state reaches every state. -/
def Strong {n k : ℕ} (δ : Aut n k) : Prop :=
  ∀ p q, ∃ w, act δ w p = q

/-- The `m`-fold power of a word. -/
def powWord {k : ℕ} (w : List (Fin k)) : ℕ → List (Fin k)
  | 0 => []
  | m + 1 => w ++ powWord w m

/-- Aperiodic: every word has a power acting as the next. -/
def Aperiodic {n k : ℕ} (δ : Aut n k) : Prop :=
  ∀ w : List (Fin k), ∃ m : ℕ,
    ∀ p, act δ (powWord w (m + 1)) p = act δ (powWord w m) p

/-- A reset word acts constantly. -/
def Reset {n k : ℕ} (δ : Aut n k) (w : List (Fin k)) : Prop :=
  ∃ s, ∀ p, act δ w p = s

theorem act_append {n k : ℕ} (δ : Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => exact ih (p := δ a p)

/-- Powers of a bijectively acting word act bijectively. -/
theorem act_pow_bijective {n k : ℕ} (δ : Aut n k)
    {w : List (Fin k)} (hw : Function.Bijective (act δ w)) :
    ∀ m : ℕ, Function.Bijective (act δ (powWord w m)) := by
  intro m
  induction m with
  | zero =>
      exact ⟨fun x y h => h, fun y => ⟨y, rfl⟩⟩
  | succ m ih =>
      show Function.Bijective (act δ (w ++ powWord w m))
      rw [show act δ (w ++ powWord w m) =
          act δ (powWord w m) ∘ act δ w from
        funext fun p => act_append δ w (powWord w m) p]
      exact ih.comp hw

/-- In an aperiodic automaton, a word acting bijectively
acts as the identity: from `w^(m+1) = w^m` as actions and
injectivity of `w^m`, cancel to get `w = id`. -/
theorem bijective_word_eq_id {n k : ℕ} (δ : Aut n k)
    (haper : Aperiodic δ) {w : List (Fin k)}
    (hw : Function.Bijective (act δ w)) (p : Fin n) :
    act δ w p = p := by
  obtain ⟨m, hm⟩ := haper w
  have hinj := (act_pow_bijective δ hw m).injective
  apply hinj
  have h := hm p
  rw [show powWord w (m + 1) = w ++ powWord w m from rfl,
    act_append] at h
  exact h

/-- In particular, every permutation letter is the identity. -/
theorem bijective_letter_eq_id {n k : ℕ} (δ : Aut n k)
    (haper : Aperiodic δ) {a : Fin k}
    (ha : Function.Bijective (δ a)) (p : Fin n) :
    δ a p = p := by
  have h := bijective_word_eq_id δ haper (w := [a]) ?_ p
  · exact h
  · exact ha

/-- If every letter is the identity, every word is. -/
theorem act_eq_id_of_letters {n k : ℕ} (δ : Aut n k)
    (hid : ∀ a p, δ a p = p) :
    ∀ (w : List (Fin k)) (p : Fin n), act δ w p = p := by
  intro w
  induction w with
  | nil => intro p; rfl
  | cons a w ih =>
      intro p
      show act δ w (δ a p) = p
      rw [hid a p]
      exact ih p

/-- Full posed bound for `n = 1`: the empty word resets. -/
theorem main_one {k : ℕ} (δ : Aut 1 k) :
    ∃ w : List (Fin k), w.length ≤ 1 - 1 ∧ Reset δ w :=
  ⟨[], by norm_num, 0, fun p => by
    show p = 0
    exact Subsingleton.elim p 0⟩

/-- Full posed bound for `n = 2`, every alphabet size:
strongly connected and aperiodic gives a reset word of
length at most `2 - 1 = 1`. Indeed a constant letter
resets at once; otherwise every letter is bijective,
hence the identity by aperiodicity, contradicting
strong connectivity. -/
theorem main_two {k : ℕ} (δ : Aut 2 k) (hstrong : Strong δ)
    (haper : Aperiodic δ) :
    ∃ w : List (Fin k), w.length ≤ 2 - 1 ∧ Reset δ w := by
  by_cases hconst : ∃ a s, ∀ p, δ a p = s
  · obtain ⟨a, s, hs⟩ := hconst
    exact ⟨[a], by norm_num, s, hs⟩
  · exfalso
    push Not at hconst
    have hid : ∀ a p, δ a p = p := by
      intro a
      apply bijective_letter_eq_id δ haper
      -- A non-constant map on two states is bijective.
      have hne : δ a 0 ≠ δ a 1 := by
        intro heq
        obtain ⟨p, hp⟩ := hconst a (δ a 0)
        fin_cases p
        · exact hp rfl
        · exact hp heq.symm
      have hinj : Function.Injective (δ a) := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all
      exact hinj.bijective_of_finite
    obtain ⟨w, hw⟩ := hstrong 0 1
    rw [act_eq_id_of_letters δ hid w 0] at hw
    exact absurd hw (by decide)

#print axioms bijective_word_eq_id
#print axioms bijective_letter_eq_id
#print axioms main_one
#print axioms main_two

end SyncAperiodic
