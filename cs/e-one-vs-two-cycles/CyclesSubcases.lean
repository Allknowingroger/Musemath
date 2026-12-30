import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

/-!
# One cycle versus two cycles — subcases (explicitly non-progress)

Stated problem: in the Massively Parallel Computation model with
local memory `n^δ` and linear total memory, does every algorithm
distinguishing one `n`-cycle from two disjoint `n/2`-cycles need
`Ω(log n)` rounds?

This file uses its own explicit definitions (cycle adjacency on
`ZMod n`, two cycles on `ZMod m × Bool`, reachability by walks).
It is **not** claimed as a proof of the posed target: the MPC
round complexity is untouched.  What is proved is the basic
structural picture behind the conjecture: both instances have the
same vertex count and every vertex has degree two in both, yet the
two-cycle instance has a walk invariant (the component label)
that the one-cycle instance lacks, and short intervals embed
injectively, so small local views cannot separate the instances.

Genuine attempt (side probes, not formalised): exact local-ball
thresholds and parallel random-contraction simulations were
computed; contraction merges in about `(log₂ n)/2` rounds in an
idealised model with unbounded component labels, which does not
respect the MPC local-memory constraint, and no `o(log n)` MPC
algorithm or unconditional lower bound was found (details in the
README).
-/

namespace CyclesSubcases

open Finset

/-- Cycle adjacency on `ZMod n`: neighbours differ by one step. -/
def cycAdj (n : ℕ) (i j : ZMod n) : Prop := j = i + 1 ∨ j = i - 1

/-- Two disjoint cycles: adjacency inside each `Bool` component. -/
def twoAdj (m : ℕ) (x y : ZMod m × Bool) : Prop :=
  y.2 = x.2 ∧ cycAdj m x.1 y.1

/-- Reachability by a walk. -/
inductive Reach {α : Type*} (adj : α → α → Prop) : α → α → Prop
  | refl (a : α) : Reach adj a a
  | step {a b c : α} : adj a b → Reach adj b c → Reach adj a c

theorem cycAdj_symm {n : ℕ} {i j : ZMod n} (h : cycAdj n i j) :
    cycAdj n j i := by
  rcases h with rfl | rfl
  · right; abel
  · left; abel

theorem cycAdj_succ (n : ℕ) (i : ZMod n) : cycAdj n i (i + 1) :=
  Or.inl rfl

/-- Every vertex of a cycle `C_n`, `n ≥ 3`, has exactly two
neighbours: degree does not distinguish the instances. -/
theorem cyc_neighbors_card {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    ({i + 1, i - 1} : Finset (ZMod n)).card = 2 := by
  rw [Finset.card_pair]
  intro h
  have h2 : (2 : ZMod n) = 0 := by linear_combination h
  have hdvd : (n : ℤ) ∣ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 n).mp (by exact_mod_cast h2)
  have hle : n ≤ 2 := by
    have := Int.natAbs_le_of_dvd_ne_zero hdvd (by norm_num)
    simpa using this
  omega

/-- Every vertex of two disjoint cycles `2C_m`, `m ≥ 3`, also has
exactly two neighbours. -/
theorem two_neighbors_card {m : ℕ} (hm : 3 ≤ m) (x : ZMod m × Bool) :
    ({(x.1 + 1, x.2), (x.1 - 1, x.2)} : Finset (ZMod m × Bool)).card = 2 := by
  rw [Finset.card_pair]
  intro h
  have h1 : x.1 + 1 = x.1 - 1 := congrArg Prod.fst h
  have h2 : (2 : ZMod m) = 0 := by linear_combination h1
  have hdvd : (m : ℤ) ∣ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 m).mp (by exact_mod_cast h2)
  have hle : m ≤ 2 := by
    have := Int.natAbs_le_of_dvd_ne_zero hdvd (by norm_num)
    simpa using this
  omega

set_option linter.style.haveILetI false in
/-- Both instances have the same number of vertices. -/
theorem card_eq (m : ℕ) [NeZero m] :
    Fintype.card (ZMod (2 * m)) = Fintype.card (ZMod m × Bool) := by
  haveI : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne m)⟩
  simp [ZMod.card]
  ring

/-- Walks in the two-cycle instance preserve the component label. -/
theorem two_reach_snd {m : ℕ} {x y : ZMod m × Bool}
    (h : Reach (twoAdj m) x y) : y.2 = x.2 := by
  induction h with
  | refl a => rfl
  | step hadj _ ih => exact ih.trans hadj.1

/-- No walk crosses between the two cycles. -/
theorem two_not_reach_cross {m : ℕ} (x : ZMod m × Bool) :
    ¬ Reach (twoAdj m) x (x.1, !x.2) := by
  intro h
  have := two_reach_snd h
  simp at this

/-- In one cycle, successor steps reach `a + k` for every `k`. -/
theorem cyc_reach_add (n : ℕ) : ∀ (k : ℕ) (a : ZMod n),
    Reach (cycAdj n) a (a + k) := by
  intro k
  induction k with
  | zero => intro a; simpa using Reach.refl a
  | succ k ih =>
      intro a
      have h := Reach.step (cycAdj_succ n a) (ih (a + 1))
      have heq : a + 1 + (k : ZMod n) = a + ((k + 1 : ℕ) : ZMod n) := by
        push_cast; abel
      rwa [heq] at h

/-- In one cycle every vertex reaches every other: no component
invariant exists. -/
theorem cyc_reach_all {n : ℕ} [NeZero n] (a b : ZMod n) :
    Reach (cycAdj n) a b := by
  have h := cyc_reach_add n (b - a).val a
  have hval : ((b - a).val : ZMod n) = b - a := ZMod.natCast_zmod_val _
  rw [hval] at h
  rwa [add_sub_cancel] at h

/-- Short intervals embed injectively in a cycle: the shifted
interval map is injective when `2r < n`, so a radius-`r` local
view is a path of `2r+1` distinct vertices in both instances
when `2r < m`. -/
theorem interval_injective {n r : ℕ} (hr : 2 * r < n) (a : ZMod n) :
    Function.Injective
      (fun j : Fin (2 * r + 1) => a + ((j : ℤ) - r : ZMod n)) := by
  intro j₁ j₂ h
  have hsub : ((j₁ : ℤ) - r : ZMod n) = ((j₂ : ℤ) - r : ZMod n) :=
    add_left_cancel h
  have hmod : ((j₁ : ℤ) - r) ≡ ((j₂ : ℤ) - r) [ZMOD n] :=
    (ZMod.intCast_eq_intCast_iff _ _ n).mp (by exact_mod_cast hsub)
  have hmod2 : (j₁ : ℤ) ≡ (j₂ : ℤ) [ZMOD n] := by
    have := Int.ModEq.add_right r hmod
    simpa using this
  have hnat : j₁.val ≡ j₂.val [MOD n] :=
    Int.natCast_modEq_iff.mp (by exact_mod_cast hmod2)
  have hlt1 : j₁.val < n := by have := j₁.isLt; omega
  have hlt2 : j₂.val < n := by have := j₂.isLt; omega
  ext
  exact Nat.ModEq.eq_of_lt_of_lt hnat hlt1 hlt2

/-- The radius-`r` ball in either instance, `2r < m`, has exactly
`2r + 1` vertices: local views agree in size. -/
theorem ball_card {n r : ℕ} (hr : 2 * r < n) (a : ZMod n) :
    (Finset.univ.image
      (fun j : Fin (2 * r + 1) => a + ((j : ℤ) - r : ZMod n))).card
      = 2 * r + 1 := by
  rw [Finset.card_image_of_injective _ (interval_injective hr a)]
  simp

set_option linter.style.haveILetI false in
theorem main_subcase {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (∀ i : ZMod (2 * m), ({i + 1, i - 1} : Finset (ZMod (2 * m))).card = 2)
      ∧ (∀ x : ZMod m × Bool,
          ({(x.1 + 1, x.2), (x.1 - 1, x.2)} : Finset (ZMod m × Bool)).card = 2)
      ∧ Fintype.card (ZMod (2 * m)) = Fintype.card (ZMod m × Bool)
      ∧ (∀ x : ZMod m × Bool, ¬ Reach (twoAdj m) x (x.1, !x.2)) := by
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨fun i => cyc_neighbors_card (by omega) i,
    fun x => two_neighbors_card hm x,
    card_eq m,
    fun x => two_not_reach_cross x⟩

#print axioms cycAdj_symm
#print axioms cyc_neighbors_card
#print axioms two_neighbors_card
#print axioms card_eq
#print axioms two_reach_snd
#print axioms two_not_reach_cross
#print axioms cyc_reach_add
#print axioms cyc_reach_all
#print axioms interval_injective
#print axioms ball_card
#print axioms main_subcase

end CyclesSubcases
