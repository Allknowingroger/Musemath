import Mathlib.Tactic

/-!
# sylver-coinage-16 — subcases (explicitly non-progress)

The posed target is who wins Sylver coinage after the opening
move 16.  Nothing here decides that.

This file uses its own explicit definitions below and is
**not** claimed as a proof of the posed target.

Proved here, explicitly non-progress:
* representability is monotone in the named set, so legality
  is antitone (`rep_mono`, `legal_anti`);
* with only 16 named, a positive integer is legal iff it is
  not a multiple of 16 (`legal_singleton_sixteen`);
* if 1 has been named, every number is representable and
  there are no legal moves (`rep_of_one_mem`,
  `no_legal_of_one_mem`);
* a finiteness bound: if `a` and `b` are named with `0 < a`,
  every `n ≥ a * (a - 1)` congruent to a multiple of `b`
  modulo `a` with quotient condition is representable; in
  particular if 16 and 17 are named every `n ≥ 240` is
  representable, so only finitely many legal moves remain
  (`rep_of_ge_of_mem`, `legal_lt_of_sixteen_seventeen`).
-/

namespace SylverSubcases

/-- `Rep S n`: `n` is a sum (with repetition) of elements of
the named set `S`, allowing the empty sum `0`. -/
inductive Rep (S : Set ℕ) : ℕ → Prop
  | zero : Rep S 0
  | add {n s : ℕ} : Rep S n → s ∈ S → Rep S (n + s)

/-- A legal move: a positive integer not representable from
the named set. -/
def Legal (S : Set ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ¬ Rep S n

theorem rep_mono {S T : Set ℕ} (h : S ⊆ T) {n : ℕ}
    (hn : Rep S n) : Rep T n := by
  induction hn with
  | zero => exact Rep.zero
  | add _ hs ih => exact Rep.add ih (h hs)

theorem legal_anti {S T : Set ℕ} (h : S ⊆ T) {n : ℕ}
    (hn : Legal T n) : Legal S n :=
  ⟨hn.1, fun hr => hn.2 (rep_mono h hr)⟩

theorem rep_add_mul {S : Set ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (x y : ℕ) :
    Rep S (x * a + y * b) := by
  induction x with
  | zero =>
    simp only [zero_mul, zero_add]
    induction y with
    | zero => simpa using Rep.zero (S := S)
    | succ k ih =>
      have : (k + 1) * b = k * b + b := by ring
      rw [this]
      exact Rep.add ih hb
  | succ k ih =>
    have h1 : (k + 1) * a + y * b = (k * a + y * b) + a := by ring
    rw [h1]
    exact Rep.add ih ha

theorem rep_singleton {a n : ℕ} :
    Rep {a} n ↔ ∃ k, n = k * a := by
  constructor
  · intro hn
    induction hn with
    | zero => exact ⟨0, by simp⟩
    | add _ hs ih =>
      obtain ⟨k, hk⟩ := ih
      simp only [Set.mem_singleton_iff] at hs
      exact ⟨k + 1, by rw [hk, hs]; ring⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simpa using Rep.zero (S := ({a} : Set ℕ))
    | succ k ih =>
      have h1 : (k + 1) * a = k * a + a := by ring
      rw [h1]
      exact Rep.add ih rfl

/-- After the opening move 16 alone, the legal replies are
exactly the positive integers that are not multiples of 16. -/
theorem legal_singleton_sixteen {n : ℕ} :
    Legal {16} n ↔ 0 < n ∧ ¬ 16 ∣ n := by
  constructor
  · rintro ⟨hn, hr⟩
    refine ⟨hn, ?_⟩
    rintro ⟨k, hk⟩
    apply hr
    rw [rep_singleton]
    exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨hn, hd⟩
    refine ⟨hn, ?_⟩
    rw [rep_singleton]
    rintro ⟨k, hk⟩
    exact hd ⟨k, by rw [hk]; ring⟩

theorem rep_of_one_mem {S : Set ℕ} (h : 1 ∈ S) (n : ℕ) :
    Rep S n := by
  induction n with
  | zero => exact Rep.zero
  | succ k ih =>
    have : k + 1 = k + 1 := rfl
    exact Rep.add ih h

theorem no_legal_of_one_mem {S : Set ℕ} (h : 1 ∈ S) (n : ℕ) :
    ¬ Legal S n :=
  fun hn => hn.2 (rep_of_one_mem h n)

/-- Finiteness criterion: if `a` and `b` are named, `0 < a`,
and `n = a * q + r` with `r < a ≤ q + 1`, then `n` is
representable (write `n = (q - r) * a + r * b` provided
`b ≡ 1 [MOD a]`; here we assume that congruence explicitly
in the form `b = a + 1`). -/
theorem rep_of_ge_of_mem {S : Set ℕ} {a n : ℕ}
    (ha : a ∈ S) (hb : a + 1 ∈ S) (ha0 : 0 < a)
    (hn : a * (a - 1) ≤ n) : Rep S n := by
  set r := n % a with hr
  set q := n / a with hq
  have hrlt : r < a := Nat.mod_lt _ ha0
  have hdecomp : n = a * q + r := (Nat.div_add_mod n a).symm
  have hqge : a - 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le ha0]
    calc (a - 1) * a = a * (a - 1) := by ring
    _ ≤ n := hn
  have hrle : r ≤ q := by omega
  obtain ⟨s, hs⟩ : ∃ s, q = r + s := ⟨q - r, by omega⟩
  have hform : n = s * a + r * (a + 1) := by
    rw [hdecomp, hs]; ring
  rw [hform]
  exact rep_add_mul ha hb _ _

/-- If 16 and 17 have both been named, every legal move is
below 240: only finitely many moves remain. -/
theorem legal_lt_of_sixteen_seventeen {S : Set ℕ}
    (h16 : 16 ∈ S) (h17 : 17 ∈ S) {n : ℕ}
    (hn : Legal S n) : n < 240 := by
  by_contra hge
  push Not at hge
  apply hn.2
  have hb : 16 + 1 ∈ S := h17
  exact rep_of_ge_of_mem h16 hb (by norm_num) (by omega)

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ n, Legal {16} n ↔ 0 < n ∧ ¬ 16 ∣ n) ∧
    (∀ (S : Set ℕ), 16 ∈ S → 17 ∈ S → ∀ n, Legal S n → n < 240) ∧
    (∀ (S : Set ℕ), 1 ∈ S → ∀ n, ¬ Legal S n) :=
  ⟨fun _ => legal_singleton_sixteen,
   fun _ h16 h17 _ hn => legal_lt_of_sixteen_seventeen h16 h17 hn,
   fun _ h _ => no_legal_of_one_mem h _⟩

#print axioms rep_mono
#print axioms legal_singleton_sixteen
#print axioms no_legal_of_one_mem
#print axioms rep_of_ge_of_mem
#print axioms legal_lt_of_sixteen_seventeen
#print axioms main_subcase

end SylverSubcases
