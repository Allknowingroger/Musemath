import Mathlib.Tactic

/-!
# Two-way two-head automata — subcases

Stated problem: are nondeterministic two-way two-head finite automata
more powerful than deterministic ones?  This file uses its own explicit
definitions and is **not** claimed as a proof of the posed target: no
separating language and no deterministic simulation is given.

What is proved is the elementary configuration landscape: reachability
in a fixed number of steps, each head moving at most one cell per step
(so at most `k` cells in `k` steps), deterministic runs being exactly
iterates of the step function and unique when the step relation is
deterministic, head-swap symmetry for symmetric transition relations,
a stationary second head when every transition keeps it still, the
finite configuration count `|Q| * (n + 2)^2` for heads on a tape of
`n + 2` cells, monotonicity of acceptance in the accepting set, and a
shortest accepting run whenever any accepting run exists.

Genuine attempt (side probes, not formalised, twohead106_search.py):
random nondeterministic two-head machines with `Q = 2, 3, 4` states on
binary inputs of lengths 4, 6, 8 (6000 instances each, accept state
`Q - 1`) accepted 5652, 5716 and 5820 instances, while the
deterministic first-choice restriction accepted only 942, 687 and 806
of the same instances — a difference of the chosen restriction, not a
separation.  Breadth-first layers of the configuration graph (the
subsets a subset construction would have to remember) had mean maximum
size 2.58, 3.56 and 4.62 and maximum 5, 13 and 23, far below the
configuration bounds 200, 300 and 400 at length 8; shortest accepting
paths were at most 8 steps.  No separating language and no simulation
was found.

Disclosure: the all-of-GitHub exact search returned 0 exact
pull requests, issues, titles and repositories, and code search
returned 13 hits by path only, including variant proof paths
`proofs/two-head-two-way-nondeterminism.R1.H1.lean` and
`proofs/two-head-two-way-nondeterminism.R2.H1.lean` upstream:
crowded/duplicate at variant level, no exact-identifier proof path.
No bodies were read and nothing was used or copied.
-/

namespace TwoHead

variable {Q σ : Type*}

/-- A configuration: a state and two head positions. -/
structure Config (Q : Type*) where
  state : Q
  head1 : ℕ
  head2 : ℕ
  deriving DecidableEq

/-- Swap the two heads. -/
def swap (c : Config Q) : Config Q := ⟨c.state, c.head2, c.head1⟩

/-- One step on a fixed tape.  The transition relation sees the state
and the two symbols under the heads and chooses a new state and two
head moves, each in `{-1, 0, 1}`; positions are clamped at the left
end by `Int.toNat`. -/
def Step (tape : ℕ → σ)
    (trans : Q → σ → σ → Q → ℤ → ℤ → Prop) (c d : Config Q) : Prop :=
  ∃ di dj, trans c.state (tape c.head1) (tape c.head2) d.state di dj ∧
    (di = -1 ∨ di = 0 ∨ di = 1) ∧ (dj = -1 ∨ dj = 0 ∨ dj = 1) ∧
    d.head1 = (c.head1 + di).toNat ∧ d.head2 = (c.head2 + dj).toNat

/-- Reachability in exactly `k` steps, for an abstract step relation. -/
inductive ReachN {C : Type*} (step : C → C → Prop) : ℕ → C → C → Prop
  | zero (c : C) : ReachN step 0 c c
  | succ {k : ℕ} {c d e : C} : ReachN step k c d → step d e →
      ReachN step (k + 1) c e

/-- Reachability in some number of steps. -/
def Reach {C : Type*} (step : C → C → Prop) (c d : C) : Prop :=
  ∃ k, ReachN step k c d

theorem reach_refl {C : Type*} (step : C → C → Prop) (c : C) :
    Reach step c c := ⟨0, ReachN.zero c⟩

theorem reach_step {C : Type*} {step : C → C → Prop} {c d : C}
    (h : step c d) : Reach step c d :=
  ⟨1, ReachN.succ (ReachN.zero c) h⟩

theorem reachN_trans {C : Type*} {step : C → C → Prop} {k m : ℕ}
    {c d e : C} (h₁ : ReachN step k c d) (h₂ : ReachN step m d e) :
    ReachN step (k + m) c e := by
  induction h₂ generalizing k with
  | zero => simpa using h₁
  | succ _ hstep ih =>
      have := ReachN.succ (ih h₁) hstep
      rwa [Nat.add_succ] at this

theorem reach_trans {C : Type*} {step : C → C → Prop} {c d e : C}
    (h₁ : Reach step c d) (h₂ : Reach step d e) : Reach step c e := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨k + m, reachN_trans hk hm⟩

/-- Acceptance: some reachable configuration has an accepting state. -/
def Accepts (tape : ℕ → σ) (trans : Q → σ → σ → Q → ℤ → ℤ → Prop)
    (accept : Q → Prop) (init : Config Q) : Prop :=
  ∃ c, Reach (Step tape trans) init c ∧ accept c.state

theorem accepts_mono {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {accept accept' : Q → Prop}
    (h : ∀ q, accept q → accept' q) {init : Config Q}
    (hacc : Accepts tape trans accept init) :
    Accepts tape trans accept' init := by
  obtain ⟨c, hr, ha⟩ := hacc
  exact ⟨c, hr, h c.state ha⟩

theorem accepts_of_accept_init {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {accept : Q → Prop}
    {init : Config Q} (h : accept init.state) :
    Accepts tape trans accept init :=
  ⟨init, reach_refl _ init, h⟩

/-- Each head moves at most one cell in one step. -/
theorem step_head_le {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {c d : Config Q}
    (h : Step tape trans c d) :
    d.head1 ≤ c.head1 + 1 ∧ c.head1 ≤ d.head1 + 1 ∧
      d.head2 ≤ c.head2 + 1 ∧ c.head2 ≤ d.head2 + 1 := by
  obtain ⟨di, dj, -, hi, hj, h1, h2⟩ := h
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [h1, h2] <;> omega

/-- In `k` steps each head moves at most `k` cells. -/
theorem reachN_head_le {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {k : ℕ} {c d : Config Q}
    (h : ReachN (Step tape trans) k c d) :
    d.head1 ≤ c.head1 + k ∧ d.head2 ≤ c.head2 + k := by
  induction h with
  | zero => simp
  | succ _ hstep ih =>
      have hs := step_head_le hstep
      constructor <;> omega

/-- A deterministic step function: reachable configurations in `k`
steps are exactly the `k`-fold iterate. -/
theorem reachN_det_iff {C : Type*} (f : C → C) (k : ℕ) (c d : C) :
    ReachN (fun a b => b = f a) k c d ↔ d = f^[k] c := by
  induction k generalizing c d with
  | zero =>
      constructor
      · intro h; cases h; rfl
      · intro h; rw [h]; exact ReachN.zero c
  | succ k ih =>
      constructor
      · intro h
        cases h with
        | succ hprev hstep =>
            rw [hstep, (ih c _).mp hprev, Function.iterate_succ_apply']
      · intro h
        rw [h, Function.iterate_succ_apply']
        exact ReachN.succ ((ih c _).mpr rfl) rfl

/-- Runs of a deterministic step relation are unique. -/
theorem reachN_unique {C : Type*} {step : C → C → Prop}
    (hdet : ∀ c d e, step c d → step c e → d = e)
    {k : ℕ} {c d e : C}
    (hd : ReachN step k c d) (he : ReachN step k c e) : d = e := by
  induction hd generalizing e with
  | zero => cases he; rfl
  | succ _ hstep ih =>
      cases he with
      | succ hprev' hstep' =>
          rw [ih hprev'] at hstep
          exact hdet _ _ _ hstep hstep'

/-- Head-swap symmetry for a symmetric transition relation. -/
theorem step_swap {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop}
    (hsym : ∀ q a b q' di dj, trans q a b q' di dj →
      trans q b a q' dj di)
    {c d : Config Q} (h : Step tape trans c d) :
    Step tape trans (swap c) (swap d) := by
  obtain ⟨di, dj, ht, hi, hj, h1, h2⟩ := h
  exact ⟨dj, di, hsym _ _ _ _ _ _ ht, hj, hi, h2, h1⟩

theorem reachN_swap {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop}
    (hsym : ∀ q a b q' di dj, trans q a b q' di dj →
      trans q b a q' dj di)
    {k : ℕ} {c d : Config Q}
    (h : ReachN (Step tape trans) k c d) :
    ReachN (Step tape trans) k (swap c) (swap d) := by
  induction h with
  | zero => exact ReachN.zero _
  | succ _ hstep ih => exact ReachN.succ ih (step_swap hsym hstep)

theorem accepts_swap {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {accept : Q → Prop}
    (hsym : ∀ q a b q' di dj, trans q a b q' di dj →
      trans q b a q' dj di)
    {init : Config Q} (h : Accepts tape trans accept init) :
    Accepts tape trans accept (swap init) := by
  obtain ⟨c, ⟨k, hk⟩, ha⟩ := h
  exact ⟨swap c, ⟨k, reachN_swap hsym hk⟩, ha⟩

/-- If every transition keeps the second head still, it never moves:
the machine is then a one-head machine in effect. -/
theorem reachN_head2_eq_of_stationary {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop}
    (hstat : ∀ q a b q' di dj, trans q a b q' di dj → dj = 0)
    {k : ℕ} {c d : Config Q}
    (h : ReachN (Step tape trans) k c d) : d.head2 = c.head2 := by
  induction h with
  | zero => rfl
  | succ _ hstep ih =>
      obtain ⟨di, dj, ht, -, -, -, h2⟩ := hstep
      rw [hstat _ _ _ _ _ _ ht] at h2
      simp at h2
      rw [h2, ih]

/-- The configurations with both heads on a tape of `n + 2` cells form
a finite set of size at most `|Q| * (n + 2)^2`. -/
theorem config_card_le [Fintype Q] [DecidableEq Q] (n : ℕ) :
    ((Finset.univ ×ˢ Finset.range (n + 2) ×ˢ Finset.range (n + 2)).image
      (fun x : Q × ℕ × ℕ => (⟨x.1, x.2.1, x.2.2⟩ : Config Q))).card ≤
      Fintype.card Q * (n + 2) ^ 2 := by
  calc _ ≤ (Finset.univ ×ˢ Finset.range (n + 2) ×ˢ
        Finset.range (n + 2)).card := Finset.card_image_le
    _ = Fintype.card Q * (n + 2) ^ 2 := by
        simp [Finset.card_product, pow_two]

theorem mem_config_finset [Fintype Q] [DecidableEq Q] {n : ℕ}
    {c : Config Q} (h1 : c.head1 ≤ n + 1) (h2 : c.head2 ≤ n + 1) :
    c ∈ (Finset.univ ×ˢ Finset.range (n + 2) ×ˢ
      Finset.range (n + 2)).image
      (fun x : Q × ℕ × ℕ => (⟨x.1, x.2.1, x.2.2⟩ : Config Q)) := by
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and]
  exact ⟨⟨c.state, c.head1, c.head2⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩

/-- A shortest accepting run exists whenever any accepting run does. -/
theorem exists_shortest_accepts {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {accept : Q → Prop}
    {init : Config Q} (h : Accepts tape trans accept init) :
    ∃ k c, ReachN (Step tape trans) k init c ∧ accept c.state ∧
      ∀ m, m < k → ¬ ∃ d, ReachN (Step tape trans) m init d ∧
        accept d.state := by
  obtain ⟨c, ⟨k, hk⟩, ha⟩ := h
  classical
  set P : ℕ → Prop := fun m => ∃ d, ReachN (Step tape trans) m init d ∧
    accept d.state with hP
  have hex : ∃ m, P m := ⟨k, c, hk, ha⟩
  obtain ⟨d, hd, ha'⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, d, hd, ha', fun m hm hlt =>
    Nat.find_min hex hm hlt⟩

theorem main_subcase {tape : ℕ → σ}
    {trans : Q → σ → σ → Q → ℤ → ℤ → Prop} {accept : Q → Prop}
    (hsym : ∀ q a b q' di dj, trans q a b q' di dj →
      trans q b a q' dj di)
    {init : Config Q} (h : Accepts tape trans accept init) :
    Accepts tape trans accept (swap init) ∧
      ∃ k c, ReachN (Step tape trans) k init c ∧ accept c.state ∧
        c.head1 ≤ init.head1 + k ∧ c.head2 ≤ init.head2 + k := by
  obtain ⟨k, c, hk, ha, -⟩ := exists_shortest_accepts h
  have hb := reachN_head_le hk
  exact ⟨accepts_swap hsym h, k, c, hk, ha, hb.1, hb.2⟩

#print axioms reach_trans
#print axioms accepts_mono
#print axioms step_head_le
#print axioms reachN_head_le
#print axioms reachN_det_iff
#print axioms reachN_unique
#print axioms step_swap
#print axioms accepts_swap
#print axioms reachN_head2_eq_of_stationary
#print axioms config_card_le
#print axioms mem_config_finset
#print axioms exists_shortest_accepts
#print axioms main_subcase

end TwoHead
