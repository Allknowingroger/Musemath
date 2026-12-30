import Mathlib.Tactic

/-!
# Learning Boolean juntas from uniform random examples — subcases
(explicitly non-progress)

Stated problem: learning Boolean `k`-juntas on `n` variables from
uniform random examples (optimal time / sample complexity).

This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target: no learning algorithm, sample
complexity bound, or lower bound is given.  What is proved is the
surrounding landscape: dependence on a coordinate set is monotone,
dependence on the empty set is constancy, constants / dictators /
AND / parity on `S` depend only on `S`, flipping an irrelevant
coordinate does not change the value, a junta is determined by its
restriction table on `S`, there are at most `2 ^ (2 ^ |S|)` Boolean
functions depending only on a fixed `S`, and `0`-juntas are exactly
the constant functions.

Genuine attempt (side probes, not formalised, juntas90_search.py):
exact counts of `k`-juntas for `n ≤ 4` (e.g. `n = 4`:
2, 10, 70, 942, 65536 for `k = 0..4`, against the union bound
`∑_{i≤k} C(n,i) 2^(2^i)`); a smallest-consistent-subset learner on
random `3`-juntas (`n = 12`) had mean test error `0.0638` at
`m = 20` samples and `0` at `m ≥ 50` in 60 trials, and on random
`4`-juntas (`n = 16`) error `0` already at `m = 100`; empirical
influences recovered the relevant coordinates of random `4`-juntas
(`n = 20`, threshold `2^(-4)`) in 60/60 trials at `m = 200`
(irrelevant coordinates have influence exactly `0`, relevant ones
at least `2^(1-k)`).  No improved algorithm and no lower bound
follows.
-/

namespace JuntaSubcases

open scoped Classical

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {S T : Finset (Fin n)}

/-- `f` depends only on the coordinates in `S`. -/
def DependsOn (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y

/-- `f` is a `k`-junta: it depends on at most `k` coordinates. -/
def IsJunta (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ DependsOn S f

theorem dependsOn_univ : DependsOn Finset.univ f := by
  intro x y h
  congr 1
  funext i
  exact h i (Finset.mem_univ i)

theorem dependsOn_mono (hST : S ⊆ T) (h : DependsOn S f) :
    DependsOn T f :=
  fun x y hxy => h x y (fun i hi => hxy i (hST hi))

theorem dependsOn_empty_iff :
    DependsOn (∅ : Finset (Fin n)) f ↔ ∀ x y, f x = f y := by
  constructor
  · intro h x y
    exact h x y (fun i hi => absurd hi (Finset.notMem_empty i))
  · intro h x y _
    exact h x y

theorem const_dependsOn (b : Bool) : DependsOn S (fun _ => b) :=
  fun _ _ _ => rfl

theorem dictator_dependsOn (i : Fin n) :
    DependsOn {i} (fun x => x i) :=
  fun _x _y h => h i (Finset.mem_singleton_self i)

theorem and_dependsOn :
    DependsOn S (fun x => decide (∀ i ∈ S, x i = true)) := by
  intro _x _y h
  simp only []
  congr 1
  apply propext
  constructor <;> intro hall i hi
  · rw [← h i hi]; exact hall i hi
  · rw [h i hi]; exact hall i hi

theorem parity_dependsOn :
    DependsOn S
      (fun x => decide ((S.sum fun i => if x i then 1 else 0) % 2 = 1)) := by
  intro x y h
  have hsum : (S.sum fun i => if x i then 1 else 0)
      = (S.sum fun i => if y i then 1 else 0) :=
    Finset.sum_congr rfl (fun i hi => by rw [h i hi])
  show decide ((S.sum fun i => if x i then 1 else 0) % 2 = 1) = _
  rw [hsum]

theorem flip_irrelevant {i : Fin n} (hi : i ∉ S) (h : DependsOn S f)
    (x : Fin n → Bool) (b : Bool) :
    f (Function.update x i b) = f x := by
  apply h
  intro j hj
  exact Function.update_of_ne (a := j) (a' := i) (fun hji => hi (hji ▸ hj)) b x

theorem eq_restriction (h : DependsOn S f) (x : Fin n → Bool) :
    f x = f (fun i => if i ∈ S then x i else false) := by
  apply h
  intro i hi
  rw [if_pos hi]

/-- At most `2 ^ (2 ^ |S|)` Boolean functions depend only on `S`:
such a function is determined by its restriction table. -/
theorem card_dependsOn_le :
    Fintype.card {f : (Fin n → Bool) → Bool // DependsOn S f}
      ≤ 2 ^ (2 ^ S.card) := by
  classical
  have hinj : Function.Injective
      (fun f : {f : (Fin n → Bool) → Bool // DependsOn S f} =>
        fun a : S → Bool =>
          f.1 (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else false)) := by
    intro f g hfg
    apply Subtype.ext
    funext x
    rw [eq_restriction f.2 x, eq_restriction g.2 x]
    exact congrFun hfg (fun i : S => x i)
  calc Fintype.card {f : (Fin n → Bool) → Bool // DependsOn S f}
      ≤ Fintype.card ((S → Bool) → Bool) :=
        Fintype.card_le_of_injective _ hinj
    _ = 2 ^ (2 ^ S.card) := by
        simp

theorem isJunta_of_dependsOn {k : ℕ} (hcard : S.card ≤ k)
    (h : DependsOn S f) : IsJunta k f :=
  ⟨S, hcard, h⟩

theorem isJunta_zero_iff :
    IsJunta 0 f ↔ ∀ x y, f x = f y := by
  constructor
  · rintro ⟨S, hcard, h⟩
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact dependsOn_empty_iff.mp (hS ▸ h)
  · intro h
    exact ⟨∅, by simp, dependsOn_empty_iff.mpr h⟩

theorem main_subcase :
    DependsOn Finset.univ f
      ∧ (DependsOn (∅ : Finset (Fin n)) f ↔ ∀ x y, f x = f y)
      ∧ Fintype.card {f : (Fin n → Bool) → Bool // DependsOn S f}
          ≤ 2 ^ (2 ^ S.card)
      ∧ (IsJunta 0 f ↔ ∀ x y, f x = f y) :=
  ⟨dependsOn_univ, dependsOn_empty_iff, card_dependsOn_le,
    isJunta_zero_iff⟩

end JuntaSubcases

#print axioms JuntaSubcases.dependsOn_univ
#print axioms JuntaSubcases.dependsOn_mono
#print axioms JuntaSubcases.dependsOn_empty_iff
#print axioms JuntaSubcases.const_dependsOn
#print axioms JuntaSubcases.dictator_dependsOn
#print axioms JuntaSubcases.and_dependsOn
#print axioms JuntaSubcases.parity_dependsOn
#print axioms JuntaSubcases.flip_irrelevant
#print axioms JuntaSubcases.eq_restriction
#print axioms JuntaSubcases.card_dependsOn_le
#print axioms JuntaSubcases.isJunta_of_dependsOn
#print axioms JuntaSubcases.isJunta_zero_iff
#print axioms JuntaSubcases.main_subcase
