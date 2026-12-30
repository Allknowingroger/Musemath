import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `vass4-pspace`, under own explicit
definitions.  The posed question -- whether reachability in a
vector addition system with states and four counters is in
polynomial space (catalogue known: between PSPACE-hard and
EXPSPACE, and shortest runs can have doubly exponential length)
-- is untouched.  What is proved here is only the elementary
calculus around it: reachability is a preorder, runs are monotone
in the counters (the coverability shadow), weighted invariants
are preserved, strictly decreasing systems have runs bounded by
the initial total, and the number of configurations in a box
`[0, B]^4` is `q * (B + 1) ^ 4`, so one such configuration is
named by logarithmically many bits in `B`.
-/

namespace VassSubcases

open Finset

variable {d q : ℕ}

/-- A configuration: a state and `d` counters. -/
abbrev Config (d q : ℕ) := Fin q × (Fin d → ℕ)

/-- A transition set: source state, integer counter update, target
state. -/
abbrev Trans (d q : ℕ) := Finset (Fin q × (Fin d → ℤ) × Fin q)

/-- One step: some transition fires and every counter moves by the
prescribed integer amount (staying a natural number). -/
def Step (T : Trans d q) (a b : Config d q) : Prop :=
  ∃ t ∈ T, t.1 = a.1 ∧ t.2.2 = b.1 ∧
    ∀ i, (b.2 i : ℤ) = (a.2 i : ℤ) + t.2.1 i

/-- Reachability: the reflexive-transitive closure of `Step`. -/
def Reach (T : Trans d q) : Config d q → Config d q → Prop :=
  Relation.ReflTransGen (Step T)

/-- Reachability in exactly `n` steps. -/
inductive ReachN (T : Trans d q) : ℕ → Config d q → Config d q → Prop
  | zero (a : Config d q) : ReachN T 0 a a
  | succ {n : ℕ} {a b c : Config d q} :
      Step T a b → ReachN T n b c → ReachN T (n + 1) a c

theorem reach_refl (T : Trans d q) (a : Config d q) : Reach T a a :=
  Relation.ReflTransGen.refl

theorem reach_trans {T : Trans d q} {a b c : Config d q} :
    Reach T a b → Reach T b c → Reach T a c :=
  Relation.ReflTransGen.trans

theorem reach_step {T : Trans d q} {a b : Config d q} :
    Step T a b → Reach T a b :=
  Relation.ReflTransGen.single

theorem reach_of_reachN {T : Trans d q} {n : ℕ} {a b : Config d q} :
    ReachN T n a b → Reach T a b := by
  intro h
  induction h with
  | zero a => exact reach_refl T a
  | succ hstep _ ih => exact reach_trans (reach_step hstep) ih

theorem reachN_add {T : Trans d q} {m n : ℕ} {a b c : Config d q} :
    ReachN T m a b → ReachN T n b c → ReachN T (m + n) a c := by
  intro h1 h2
  induction h1 with
  | zero a => simpa using h2
  | succ hstep _ ih =>
      rw [Nat.add_right_comm]
      exact ReachN.succ hstep (ih h2)

/-- Shifting every counter up by `v`. -/
def shift (a : Config d q) (v : Fin d → ℕ) : Config d q :=
  (a.1, fun i => a.2 i + v i)

theorem step_shift {T : Trans d q} {a b : Config d q} (v : Fin d → ℕ) :
    Step T a b → Step T (shift a v) (shift b v) := by
  rintro ⟨t, ht, h1, h2, hupd⟩
  refine ⟨t, ht, h1, h2, fun i => ?_⟩
  simp only [shift]
  have h := hupd i
  push_cast
  linarith

/-- Monotonicity: a run can be replayed from any larger starting
configuration, ending equally larger.  This is the shadow behind
coverability being easier than reachability. -/
theorem reach_shift {T : Trans d q} {a b : Config d q} (v : Fin d → ℕ) :
    Reach T a b → Reach T (shift a v) (shift b v) := by
  intro h
  induction h with
  | refl => exact reach_refl T _
  | tail _ hstep ih => exact reach_trans ih (reach_step (step_shift v hstep))

theorem reachN_shift {T : Trans d q} {n : ℕ} {a b : Config d q}
    (v : Fin d → ℕ) :
    ReachN T n a b → ReachN T n (shift a v) (shift b v) := by
  intro h
  induction h with
  | zero a => exact ReachN.zero _
  | succ hstep _ ih => exact ReachN.succ (step_shift v hstep) ih

/-- Coverability shadow: from a shifted start one can cover the
shifted target. -/
theorem exists_cover_of_reach {T : Trans d q} {a b : Config d q}
    (v : Fin d → ℕ) (h : Reach T a b) :
    ∃ c, Reach T (shift a v) c ∧ ∀ i, b.2 i + v i ≤ c.2 i :=
  ⟨shift b v, reach_shift v h, fun _ => le_rfl⟩

/-- Total of all counters. -/
def total (a : Config d q) : ℕ := ∑ i, a.2 i

theorem total_shift (a : Config d q) (v : Fin d → ℕ) :
    total (shift a v) = total a + ∑ i, v i := by
  simp [total, shift, Finset.sum_add_distrib]

theorem counter_le_of_step {T : Trans d q} {a b : Config d q}
    (hT : ∀ t ∈ T, ∀ i, t.2.1 i ≤ 0) (h : Step T a b) (i : Fin d) :
    b.2 i ≤ a.2 i := by
  obtain ⟨t, ht, -, -, hupd⟩ := h
  have hle : (b.2 i : ℤ) ≤ (a.2 i : ℤ) := by
    rw [hupd i]; have := hT t ht i; linarith
  exact_mod_cast hle

theorem total_le_of_step {T : Trans d q} {a b : Config d q}
    (hT : ∀ t ∈ T, ∀ i, t.2.1 i ≤ 0) (h : Step T a b) :
    total b ≤ total a :=
  Finset.sum_le_sum fun i _ => counter_le_of_step hT h i

theorem total_lt_of_step {T : Trans d q} {a b : Config d q}
    (hT : ∀ t ∈ T, (∀ i, t.2.1 i ≤ 0) ∧ ∃ i, t.2.1 i < 0)
    (h : Step T a b) :
    total b < total a := by
  obtain ⟨t, ht, -, -, hupd⟩ := h
  obtain ⟨hle, i₀, hi₀⟩ := hT t ht
  apply Finset.sum_lt_sum
  · intro i _
    have hle' : (b.2 i : ℤ) ≤ (a.2 i : ℤ) := by
      rw [hupd i]; have := hle i; linarith
    exact_mod_cast hle'
  · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hlt : (b.2 i₀ : ℤ) < (a.2 i₀ : ℤ) := by
      rw [hupd i₀]; linarith
    exact_mod_cast hlt

/-- A system whose every transition strictly decreases the total
has runs of length at most the initial total: the bounded-run
shadow, far from the doubly exponential shortest runs of the
general problem. -/
theorem reachN_length_le_total {T : Trans d q} {n : ℕ}
    {a b : Config d q}
    (hT : ∀ t ∈ T, (∀ i, t.2.1 i ≤ 0) ∧ ∃ i, t.2.1 i < 0)
    (h : ReachN T n a b) :
    n + total b ≤ total a := by
  induction h with
  | zero a => simp
  | succ hstep _ ih =>
      have hlt := total_lt_of_step hT hstep
      omega

/-- Weighted invariants: if every transition preserves the
`w`-weighted counter sum, so does every run. -/
theorem weighted_invariant {T : Trans d q} {a b : Config d q}
    (w : Fin d → ℤ)
    (hT : ∀ t ∈ T, ∑ i, w i * t.2.1 i = 0)
    (h : Reach T a b) :
    ∑ i, w i * (b.2 i : ℤ) = ∑ i, w i * (a.2 i : ℤ) := by
  induction h with
  | refl => rfl
  | @tail b c _ hstep ih =>
      obtain ⟨t, ht, -, -, hupd⟩ := hstep
      have hsum : ∑ i, w i * t.2.1 i = 0 := hT t ht
      have hstep' : ∑ i, w i * (c.2 i : ℤ) = ∑ i, w i * (b.2 i : ℤ) := by
        have h1 : ∑ i, w i * (c.2 i : ℤ)
            = ∑ i, (w i * (b.2 i : ℤ) + w i * t.2.1 i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hupd i]; ring
        rw [h1, Finset.sum_add_distrib, hsum, add_zero]
      rw [hstep', ih]

/-- Parity shadow: if every transition moves counter `i` by an even
amount, its parity never changes. -/
theorem even_sub_of_reach {T : Trans d q} {a b : Config d q} (i : Fin d)
    (hT : ∀ t ∈ T, Even (t.2.1 i)) (h : Reach T a b) :
    Even ((b.2 i : ℤ) - (a.2 i : ℤ)) := by
  induction h with
  | refl => simp
  | @tail b c _ hstep ih =>
      obtain ⟨t, ht, -, -, hupd⟩ := hstep
      have hev : Even ((c.2 i : ℤ) - (b.2 i : ℤ)) := by
        rw [hupd i]
        simpa using hT t ht
      have := Even.add hev ih
      rwa [show (c.2 i : ℤ) - (b.2 i : ℤ) + ((b.2 i : ℤ) - (a.2 i : ℤ))
          = (c.2 i : ℤ) - (a.2 i : ℤ) by ring] at this

/-- Configurations in a box: `q` states and each of `d` counters in
`[0, B]`. -/
def box (d q B : ℕ) : Finset (Config d q) :=
  Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.range (B + 1))

theorem card_box : (box d q B).card = q * (B + 1) ^ d := by
  simp [box, Fintype.card_piFinset]

theorem card_box_four (B : ℕ) : (box 4 q B).card = q * (B + 1) ^ 4 :=
  card_box

theorem mem_box {a : Config d q} {B : ℕ} :
    a ∈ box d q B ↔ ∀ i, a.2 i ≤ B := by
  simp only [box, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro h i; have := h i; omega
  · intro h i; have := h i; omega

/-- Naming a boxed configuration: counters below `2 ^ k` give at
most `2 ^ (4k)` counter tuples in dimension four, i.e. `4k` bits
for the counters. -/
theorem scale_window (k : ℕ) : (2 ^ k) ^ 4 = 2 ^ (4 * k) := by
  rw [← pow_mul]; ring_nf

theorem box_le_pow (q B : ℕ) : q * (B + 1) ^ 4 ≤ (q + B + 1) ^ 5 := by
  have h1 : q ≤ q + B + 1 := by omega
  have h2 : (B + 1) ^ 4 ≤ (q + B + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  calc q * (B + 1) ^ 4 ≤ (q + B + 1) * (q + B + 1) ^ 4 :=
        Nat.mul_le_mul h1 h2
    _ = (q + B + 1) ^ 5 := by ring

theorem main_subcase {T : Trans 4 q} {a b : Config 4 q} (B : ℕ)
    (h : Reach T a b) (v : Fin 4 → ℕ) :
    Reach T (shift a v) (shift b v) ∧ (box 4 q B).card = q * (B + 1) ^ 4 :=
  ⟨reach_shift v h, card_box_four B⟩

#print axioms reach_trans
#print axioms reach_of_reachN
#print axioms reachN_add
#print axioms step_shift
#print axioms reach_shift
#print axioms reachN_shift
#print axioms exists_cover_of_reach
#print axioms total_shift
#print axioms counter_le_of_step
#print axioms total_le_of_step
#print axioms total_lt_of_step
#print axioms reachN_length_le_total
#print axioms weighted_invariant
#print axioms even_sub_of_reach
#print axioms card_box
#print axioms card_box_four
#print axioms mem_box
#print axioms scale_window
#print axioms box_le_pow
#print axioms main_subcase

end VassSubcases
