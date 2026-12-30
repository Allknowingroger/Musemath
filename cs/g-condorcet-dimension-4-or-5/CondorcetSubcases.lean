import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# g-condorcet-dimension-4-or-5 — non-progress subcases (entry 553)

Own explicit definitions.  The posed question — maximum
Condorcet dimension `4` or `5`, catalogue lower bound `4`,
upper bound `5` — is untouched; no embedding construction in
dimension `4`, and no tournament shown to need dimension `5`,
is given here.

Proved shadows: a tournament relation is irreflexive, total on
distinct alternatives and antisymmetric; a transitive
tournament on a nonempty finite set has a Condorcet winner
(maximum outdegree), while the explicit `3`-cycle is a
tournament with no Condorcet winner; majority over an odd
number of strict rankings is again a tournament, unanimous
pairwise preference is majority preference, and an alternative
ranked first by every voter is the majority Condorcet winner;
spatial preference by squared distance is irreflexive and
asymmetric, squared distance is nonnegative, zero on the
diagonal and symmetric, and appending a zero coordinate
preserves squared distance and hence spatial preference (the
dimension-monotonicity shadow: a representation in dimension
`d` is one in dimension `d + 1`); on the line, moving an
alternative towards the voter never makes it farther
(single-peaked shadow); there are `2 ^ (n * n)` Boolean
relations on `n` alternatives; `4 < 5`.
-/

namespace CondorcetSubcases

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

/-- A tournament: exactly one direction holds between distinct
alternatives, and nothing beats itself. -/
def IsTournament (beat : α → α → Prop) : Prop :=
  (∀ a, ¬ beat a a) ∧
    ∀ a b, a ≠ b → (beat a b ∧ ¬ beat b a) ∨ (beat b a ∧ ¬ beat a b)

/-- `a` beats every other alternative. -/
def IsCondorcetWinner (beat : α → α → Prop) (a : α) : Prop :=
  ∀ b, b ≠ a → beat a b

omit [Fintype α] [DecidableEq α] in
theorem tournament_irrefl {beat : α → α → Prop} (h : IsTournament beat)
    (a : α) : ¬ beat a a :=
  h.1 a

omit [Fintype α] [DecidableEq α] in
theorem tournament_total {beat : α → α → Prop} (h : IsTournament beat)
    {a b : α} (hab : a ≠ b) : beat a b ∨ beat b a := by
  rcases h.2 a b hab with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1

omit [Fintype α] [DecidableEq α] in
theorem tournament_antisymm {beat : α → α → Prop} (h : IsTournament beat)
    {a b : α} (hab : beat a b) : ¬ beat b a := by
  have hne : a ≠ b := fun he => h.1 a (he ▸ hab)
  rcases h.2 a b hne with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact h2
  · exact absurd hab h2

omit [DecidableEq α] in
/-- A transitive tournament on a nonempty finite set has a
Condorcet winner: take an alternative of maximum outdegree. -/
theorem exists_winner_of_transitive [Nonempty α] {beat : α → α → Prop}
    (ht : IsTournament beat)
    (htrans : ∀ a b c, beat a b → beat b c → beat a c) :
    ∃ a, IsCondorcetWinner beat a := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
    (fun x => (Finset.univ.filter (fun y => beat x y)).card)
    Finset.univ_nonempty
  refine ⟨a, fun b hb => ?_⟩
  by_contra hba
  have hbeat : beat b a := by
    rcases tournament_total ht hb with h | h
    · exact h
    · exact absurd h hba
  have hsub : Finset.univ.filter (fun y => beat a y) ⊂
      Finset.univ.filter (fun y => beat b y) := by
    constructor
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact htrans b a y hbeat hy
    · intro hle
      have ha_mem : a ∈ Finset.univ.filter (fun y => beat b y) := by
        simp [hbeat]
      have := hle ha_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ht.1 a this
  have hcard := Finset.card_lt_card hsub
  have hmax := ha b (Finset.mem_univ b)
  omega

/-- The explicit 3-cycle. -/
def cycle3 : Fin 3 → Fin 3 → Prop := fun a b =>
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

theorem cycle3_tournament : IsTournament cycle3 := by
  unfold IsTournament cycle3
  decide

theorem cycle3_no_winner : ¬ ∃ a, IsCondorcetWinner cycle3 a := by
  unfold IsCondorcetWinner cycle3
  decide

/-- Votes for `a` over `b` under strict rankings `rank`. -/
def votes (rank : β → α → ℕ) (a b : α) : ℕ :=
  (Finset.univ.filter (fun v => rank v a < rank v b)).card

/-- Majority preference: strictly more voters rank `a` above `b`. -/
def majority (rank : β → α → ℕ) (a b : α) : Prop :=
  votes rank b a < votes rank a b

omit [Fintype α] [DecidableEq α] in
theorem votes_add {rank : β → α → ℕ}
    (hinj : ∀ v, Function.Injective (rank v)) {a b : α} (hab : a ≠ b) :
    votes rank a b + votes rank b a = Fintype.card β := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun v => rank v a < rank v b)
  have hcompl : Finset.univ.filter (fun v => ¬ rank v a < rank v b) =
      Finset.univ.filter (fun v => rank v b < rank v a) := by
    apply Finset.filter_congr
    intro v _
    constructor
    · intro hv
      have hne : rank v a ≠ rank v b := fun he => hab (hinj v he)
      omega
    · intro hv hv'
      omega
  unfold votes
  rw [hcompl] at h
  simpa using h

omit [Fintype α] [DecidableEq α] in
/-- Majority over an odd number of strict rankings is a tournament. -/
theorem majority_tournament {rank : β → α → ℕ}
    (hinj : ∀ v, Function.Injective (rank v))
    (hodd : Odd (Fintype.card β)) : IsTournament (majority rank) := by
  constructor
  · intro a h
    exact lt_irrefl _ h
  · intro a b hab
    have hsum := votes_add hinj hab
    obtain ⟨k, hk⟩ := hodd
    unfold majority
    omega

omit [Fintype α] [DecidableEq α] in
theorem majority_of_unanimous [Nonempty β] {rank : β → α → ℕ}
    {a b : α} (h : ∀ v, rank v a < rank v b) : majority rank a b := by
  unfold majority votes
  have h1 : Finset.univ.filter (fun v => rank v a < rank v b) = Finset.univ :=
    Finset.filter_true_of_mem (fun v _ => h v)
  have h2 : Finset.univ.filter (fun v => rank v b < rank v a) = ∅ :=
    Finset.filter_false_of_mem (fun v _ hv => by
      have := h v; omega)
  rw [h1, h2]
  simp [Fintype.card_pos]

omit [Fintype α] [DecidableEq α] in
/-- An alternative ranked first by every voter is the majority
Condorcet winner. -/
theorem winner_of_top [Nonempty β] {rank : β → α → ℕ} {a : α}
    (h : ∀ v b, b ≠ a → rank v a < rank v b) :
    IsCondorcetWinner (majority rank) a :=
  fun b hb => majority_of_unanimous (fun v => h v b hb)

/-- Squared Euclidean distance in dimension `d`. -/
def sqDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, (x i - y i) ^ 2

theorem sqDist_self {d : ℕ} (x : Fin d → ℝ) : sqDist x x = 0 := by
  simp [sqDist]

theorem sqDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg (fun _i _ => sq_nonneg _)

theorem sqDist_comm {d : ℕ} (x y : Fin d → ℝ) :
    sqDist x y = sqDist y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Append a zero coordinate. -/
def embed {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  fun i => if h : i.val < d then x ⟨i.val, h⟩ else 0

theorem sqDist_embed {d : ℕ} (x y : Fin d → ℝ) :
    sqDist (embed x) (embed y) = sqDist x y := by
  unfold sqDist
  rw [Fin.sum_univ_castSucc]
  have hlast : embed x (Fin.last d) - embed y (Fin.last d) = 0 := by
    simp [embed]
  rw [hlast]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [embed, i.isLt]

/-- Spatial preference: voter `v` prefers `a` to `b` when `a` is
strictly closer. -/
def prefers {d : ℕ} (v a b : Fin d → ℝ) : Prop :=
  sqDist v a < sqDist v b

theorem prefers_irrefl {d : ℕ} (v a : Fin d → ℝ) : ¬ prefers v a a :=
  lt_irrefl _

theorem prefers_asymm {d : ℕ} {v a b : Fin d → ℝ}
    (h : prefers v a b) : ¬ prefers v b a :=
  fun h' => lt_asymm h h'

/-- Appending a zero coordinate preserves spatial preference:
the dimension-monotonicity shadow. -/
theorem prefers_embed {d : ℕ} (v a b : Fin d → ℝ) :
    prefers (embed v) (embed a) (embed b) ↔ prefers v a b := by
  unfold prefers
  rw [sqDist_embed, sqDist_embed]

/-- Single-peaked shadow on the line: if `a ≤ b ≤ v` then `b`
is no farther from the voter than `a`. -/
theorem line_closer_right {v a b : ℝ} (hab : a ≤ b) (hbv : b ≤ v) :
    (v - b) ^ 2 ≤ (v - a) ^ 2 := by
  nlinarith [sq_nonneg (v - b), sq_nonneg (b - a)]

theorem line_closer_left {v a b : ℝ} (hvb : v ≤ b) (hba : b ≤ a) :
    (v - b) ^ 2 ≤ (v - a) ^ 2 := by
  nlinarith [sq_nonneg (b - v), sq_nonneg (a - b)]

/-- There are `2 ^ (n * n)` Boolean relations on `n` alternatives. -/
theorem card_relations :
    Fintype.card (α → α → Bool) = 2 ^ (Fintype.card α * Fintype.card α) := by
  simp [pow_mul]

theorem constants_window : (4 : ℝ) < 5 ∧ (5 : ℝ) - 4 = 1 := by
  norm_num

omit [Fintype α] [DecidableEq α] in
theorem main_subcase [Nonempty α] [Nonempty β] {rank : β → α → ℕ}
    (hinj : ∀ v, Function.Injective (rank v))
    (hodd : Odd (Fintype.card β)) :
    IsTournament (majority rank) ∧ (4 : ℝ) < 5 :=
  ⟨majority_tournament hinj hodd, by norm_num⟩

#print axioms tournament_irrefl
#print axioms tournament_total
#print axioms tournament_antisymm
#print axioms exists_winner_of_transitive
#print axioms cycle3_tournament
#print axioms cycle3_no_winner
#print axioms votes_add
#print axioms majority_tournament
#print axioms majority_of_unanimous
#print axioms winner_of_top
#print axioms sqDist_self
#print axioms sqDist_nonneg
#print axioms sqDist_comm
#print axioms sqDist_embed
#print axioms prefers_irrefl
#print axioms prefers_asymm
#print axioms prefers_embed
#print axioms line_closer_right
#print axioms line_closer_left
#print axioms card_relations
#print axioms constants_window
#print axioms main_subcase

end CondorcetSubcases
