import Mathlib.Tactic

/-!
# primitive-words-not-cf — subcases (explicitly non-progress)

Stated problem: over `{0,1}`, let `Q` be the set of primitive
words (nonempty words that are not a power `u^k`, `k ≥ 2`, of a
shorter word). Is `Q` context-free? This is a long-standing open
conjecture (Dömösi–Horváth–Ito); `Q` is known not to be
unambiguous, deterministic or linear context-free.

The upstream definitions were not in the extracted statement, so
this file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target. The context-freeness
question itself is untouched.

Genuine attempt: primitive binary word counts for lengths
`1..16` computed exactly (`2,2,6,12,30,54,126,240,504,990,2046,
4020,8190,16254,32730,65280`, matching the Möbius formula);
`a^i b^j` (`i,j ≥ 1`) is always primitive and words with exactly
two `1`s are non-primitive only in the obvious periodic cases,
so the standard pumping/intersection routes give no
contradiction. That computation is a side probe, not formalised.

Proved subcases, explicitly non-progress:
* every one-letter word is primitive;
* a word of prime length that is not constant is primitive;
* a constant word of length at least two is not primitive;
* `w ++ w` is not primitive for nonempty `w`;
* primitivity is preserved under reversal.
-/

namespace PrimitiveWords

variable {α : Type*}

/-- `powWord u k` is `u` repeated `k` times. -/
def powWord (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => u ++ powWord u k

/-- A word is primitive if it is nonempty and not a power with
exponent at least two. -/
def IsPrimitive (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u k, 2 ≤ k → w ≠ powWord u k

theorem length_powWord (u : List α) (k : ℕ) :
    (powWord u k).length = k * u.length := by
  induction k with
  | zero => simp [powWord]
  | succ k ih =>
    simp [powWord, ih, Nat.succ_mul, Nat.add_comm]

theorem powWord_singleton (a : α) (k : ℕ) :
    powWord [a] k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powWord, ih, List.replicate_succ]

theorem primitive_singleton (a : α) : IsPrimitive [a] := by
  refine ⟨by simp, fun u k hk h => ?_⟩
  have hlen := congrArg List.length h
  rw [length_powWord] at hlen
  simp at hlen
  have : k ≤ 1 := Nat.le_of_dvd (by norm_num) ⟨u.length, hlen⟩
  omega

theorem not_primitive_powWord (u : List α) {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPrimitive (powWord u k) :=
  fun h => h.2 u k hk rfl

theorem not_primitive_append_self {w : List α} :
    ¬ IsPrimitive (w ++ w) := by
  have : w ++ w = powWord w 2 := by simp [powWord]
  rw [this]
  exact not_primitive_powWord w (by norm_num)

theorem not_primitive_replicate {a : α} {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPrimitive (List.replicate n a) := by
  rw [← powWord_singleton]
  exact not_primitive_powWord [a] hn

/-- A non-constant word of prime length is primitive: a power
decomposition would force the period to have length one. -/
theorem primitive_of_prime_length {w : List α} (hp : w.length.Prime)
    (hconst : ∀ a, w ≠ List.replicate w.length a) :
    IsPrimitive w := by
  refine ⟨fun h => by simp [h] at hp; exact (by decide : ¬ Nat.Prime 0) hp, fun u k hk h => ?_⟩
  have hlen := congrArg List.length h
  rw [length_powWord] at hlen
  have hk_dvd : k ∣ w.length := ⟨u.length, hlen⟩
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hk_dvd) with hk1 | hkp
  · omega
  · have hu : u.length = 1 := by
      rw [hkp] at hlen
      have hpos : 0 < w.length := hp.pos
      nlinarith [hlen, hpos]
    obtain ⟨a, rfl⟩ : ∃ a, u = [a] := by
      cases u with
      | nil => simp at hu
      | cons a u' =>
        cases u' with
        | nil => exact ⟨a, rfl⟩
        | cons b u'' => simp at hu
    apply hconst a
    rw [h, powWord_singleton]
    congr 1
    simp [hkp]

theorem powWord_append_self (u : List α) (k : ℕ) :
    powWord u k ++ u = u ++ powWord u k := by
  induction k with
  | zero => simp [powWord]
  | succ k ih => simp only [powWord, List.append_assoc, ih]

theorem reverse_powWord (u : List α) (k : ℕ) :
    (powWord u k).reverse = powWord u.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [powWord, List.reverse_append, ih, powWord_append_self]

theorem primitive_reverse {w : List α} (h : IsPrimitive w) :
    IsPrimitive w.reverse := by
  refine ⟨fun hr => h.1 (by
    have := congrArg List.reverse hr
    simpa using this), fun u k hk hr => ?_⟩
  apply h.2 u.reverse k hk
  have := congrArg List.reverse hr
  rwa [reverse_powWord, List.reverse_reverse] at this

theorem main_subcase {w : List α} (hp : w.length.Prime)
    (hconst : ∀ a, w ≠ List.replicate w.length a) :
    IsPrimitive w ∧ IsPrimitive w.reverse :=
  ⟨primitive_of_prime_length hp hconst,
   primitive_reverse (primitive_of_prime_length hp hconst)⟩

end PrimitiveWords

#print axioms PrimitiveWords.primitive_singleton
#print axioms PrimitiveWords.not_primitive_append_self
#print axioms PrimitiveWords.not_primitive_replicate
#print axioms PrimitiveWords.primitive_of_prime_length
#print axioms PrimitiveWords.primitive_reverse
#print axioms PrimitiveWords.main_subcase
