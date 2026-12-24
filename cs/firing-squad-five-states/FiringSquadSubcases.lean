import Mathlib.Tactic

/-!
# firing-squad-five-states — subcases (explicitly non-progress)

Stated problem: a line of `n ≥ 2` identical finite-state cells,
each seeing its two neighbours (or the border), starts with the
leftmost cell in a 'general' state and all others quiescent;
quiescent cells with quiescent or border neighbours stay
quiescent.  A solution makes all cells enter the 'fire' state
simultaneously and for the first time at time `2n - 2` (the
minimum possible), for every `n`.  Six states suffice
(Mazoyer 1987) and four do not.  Does a solution with five
states (quiescent, general and fire included) exist?

The upstream definitions (`Rule`, `MinimalTimeSolution`) were
not in the extracted statement, so this file uses its own
explicit definitions below.  It is **not** claimed as a proof
of the posed target: existence of a five-state rule is
untouched.

Genuine attempt: annealed local search over 5-state rule
tables (180 entries, quiescence constraints fixed), scoring
early firing plus non-firing at time `2n - 2` for `n = 2..12`;
11 restarts in 50 seconds, best score 1000, far from a
solution (no length synchronised).  No SAT/CP solver was
available locally.  This matches the known difficulty: the
5-state question has been open since 1987, with rules known
to synchronise lengths `2..14` but fail at `15`.

Proved subcases, explicitly non-progress:

* `front_quiescent`: cell `i` is still quiescent at every
  time `t < i` (the general's influence travels at speed 1);
* `agreement_of_lt`: for `n < m`, the length-`n` and
  length-`m` evolutions agree at cell `i < n` at every time
  `t` with `i + t + 2 < 2n` (the right border's influence
  cannot return before time `2n - 2`);
* `two_mul_le_syncTime_add_two`: hence any rule that
  synchronises every length `n ≥ 2` for the first time at
  some time `T n` satisfies `2n ≤ T n + 2`, i.e. `2n - 2`
  really is the minimum possible synchronisation time;
* `three_le_card`: at least three states are necessary.
-/

namespace FiringSquad

/-- A firing-squad rule on state type `α`, with distinguished
quiescent, general and fire states.  Neighbours are `Option α`,
with `none` for the border. -/
structure Rule (α : Type*) where
  δ : Option α → α → Option α → α
  Q : α
  G : α
  F : α
  Q_ne_G : Q ≠ G
  Q_ne_F : Q ≠ F
  G_ne_F : G ≠ F
  quiescent : ∀ l r : Option α,
    (l = none ∨ l = some Q) → (r = none ∨ r = some Q) →
    δ l Q r = Q

variable {α : Type*} (R : Rule α)

/-- One step of the length-`n` line. -/
def step (R : Rule α) (n : ℕ) (cfg : ℕ → α) (i : ℕ) : α :=
  R.δ (if i = 0 then none else some (cfg (i - 1))) (cfg i)
    (if i + 1 = n then none else some (cfg (i + 1)))

/-- The configuration of the length-`n` line at time `t`:
cell `0` starts as the general, every other cell quiescent. -/
def cfgAt (R : Rule α) (n t : ℕ) : ℕ → α :=
  (step R n)^[t] (fun i => if i = 0 then R.G else R.Q)

theorem cfgAt_zero (n i : ℕ) :
    cfgAt R n 0 i = if i = 0 then R.G else R.Q := rfl

theorem cfgAt_succ (n t i : ℕ) :
    cfgAt R n (t + 1) i = step R n (cfgAt R n t) i := by
  simp [cfgAt, Function.iterate_succ_apply']

/-- First-time synchronisation of the length-`n` line at
time `T`: every cell fires at time `T`, and no cell fires
earlier. -/
def SyncFirst (R : Rule α) (n T : ℕ) : Prop :=
  (∀ i : ℕ, i < n → cfgAt R n T i = R.F) ∧
    ∀ t : ℕ, t < T → ∀ i : ℕ, i < n → cfgAt R n t i ≠ R.F

/-- The general's influence travels at speed one: cell `i`
is still quiescent at every time `t < i`. -/
theorem front_quiescent (n : ℕ) :
    ∀ t i : ℕ, i < n → t < i → cfgAt R n t i = R.Q := by
  intro t
  induction t with
  | zero =>
      intro i _ hi
      rw [cfgAt_zero, if_neg (show i ≠ 0 by omega)]
  | succ t ih =>
      intro i hi hti
      have hi0 : i ≠ 0 := by omega
      rw [cfgAt_succ]
      unfold step
      rw [if_neg hi0, ih i hi (by omega)]
      apply R.quiescent
      · right
        congr 1
        exact ih (i - 1) (by omega) (by omega)
      · by_cases h : i + 1 = n
        · left; rw [if_pos h]
        · right
          rw [if_neg h]
          congr 1
          exact ih (i + 1) (by omega) (by omega)

/-- Agreement between two lengths: for `n < m`, cell `i < n`
evolves identically in the length-`n` and length-`m` lines
at every time `t` with `i + t + 2 < 2n`.  The right border
of the shorter line cannot influence cell `i` before then:
the general's signal must first reach the far end. -/
theorem agreement_of_lt {n m : ℕ} (hnm : n < m) :
    ∀ t i : ℕ, i < n → i + t + 2 < 2 * n →
      cfgAt R n t i = cfgAt R m t i := by
  intro t
  induction t with
  | zero =>
      intro i _ _
      rw [cfgAt_zero, cfgAt_zero]
  | succ t ih =>
      intro i hi hbound
      by_cases hright : i + 1 = n
      · -- The far cell of the short line: both sides are
        -- still quiescent, by the front lemma.
        have ht : t + 2 < n := by omega
        have h1 : cfgAt R n (t + 1) i = R.Q :=
          front_quiescent R n (t + 1) i hi (by omega)
        have h2 : cfgAt R m (t + 1) i = R.Q :=
          front_quiescent R m (t + 1) i (by omega) (by omega)
        rw [h1, h2]
      · rw [cfgAt_succ, cfgAt_succ]
        unfold step
        have hrightm : i + 1 ≠ m := by omega
        rw [if_neg hright, if_neg hrightm]
        have hcenter : cfgAt R n t i = cfgAt R m t i :=
          ih i hi (by omega)
        have hright' : cfgAt R n t (i + 1) = cfgAt R m t (i + 1) :=
          ih (i + 1) (by omega) (by omega)
        by_cases hi0 : i = 0
        · rw [if_pos hi0, if_pos hi0, hcenter, hright']
        · rw [if_neg hi0, if_neg hi0, hcenter, hright',
            ih (i - 1) (by omega) (by omega)]

/-- The minimum possible synchronisation time: any rule that
synchronises every length `n ≥ 2` for the first time at some
time `T` (depending on `n`) satisfies `2n ≤ T + 2` for the
length-`n` line, i.e. `T ≥ 2n - 2`. -/
theorem two_mul_le_syncTime_add_two
    (hsync : ∀ m : ℕ, 2 ≤ m → ∃ T : ℕ, SyncFirst R m T)
    {n T : ℕ} (hn : 2 ≤ n) (hT : SyncFirst R n T) :
    2 * n ≤ T + 2 := by
  by_contra hlt
  push Not at hlt
  -- The far cell fires at time `T`, so `n - 1 ≤ T` by the front.
  have hfront : n ≤ T + 1 := by
    by_contra hc
    push Not at hc
    have hq := front_quiescent R n T (n - 1) (by omega) (by omega)
    rw [hT.1 (n - 1) (by omega)] at hq
    exact R.Q_ne_F hq.symm
  -- Compare with the longer line of length `T + 2`.
  obtain ⟨Tm, hTm⟩ := hsync (T + 2) (by omega)
  have hagree : cfgAt R n T 0 = cfgAt R (T + 2) T 0 :=
    agreement_of_lt R (by omega) T 0 (by omega) (by omega)
  have hfire : cfgAt R (T + 2) T 0 = R.F := by
    rw [← hagree]; exact hT.1 0 (by omega)
  -- So the longer line's first firing time is at most `T`.
  have hTm_le : Tm ≤ T := by
    by_contra hc
    push Not at hc
    exact hTm.2 T hc 0 (by omega) hfire
  -- But its far cell is quiescent before time `T + 1`.
  have hq := front_quiescent R (T + 2) Tm (T + 1) (by omega)
    (by omega)
  rw [hTm.1 (T + 1) (by omega)] at hq
  exact R.Q_ne_F hq.symm

/-- At least three states are necessary: quiescent, general
and fire are pairwise distinct. -/
theorem three_le_card [Fintype α] [DecidableEq α] (R' : Rule α) : 3 ≤ Fintype.card α := by
  have h : ({R'.Q, R'.G, R'.F} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [R'.G_ne_F]
    · simp [R'.Q_ne_G, R'.Q_ne_F]
  calc 3 = ({R'.Q, R'.G, R'.F} : Finset α).card := h.symm
    _ ≤ Fintype.card α := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)

#print axioms front_quiescent
#print axioms agreement_of_lt
#print axioms two_mul_le_syncTime_add_two
#print axioms three_le_card

end FiringSquad
