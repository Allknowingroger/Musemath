import Mathlib.Tactic

/-!
# positional-nash-reachability-games — subcases (explicitly non-progress)

Stated problem: in a finite turn-based multiplayer reachability game
(each vertex owned by a player, each player with a target set, play
from a fixed start vertex), does a positional Nash equilibrium always
exist?  Known from the statement: yes when targets are absorbing;
pure equilibria with memory always exist; the positional,
non-absorbing case is open.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  A unilateral deviation by
player `i` against a fixed positional profile `σ` is modelled by the
reachability relation `Step`: at `i`-owned vertices the deviator may
choose any successor, elsewhere the profile choice is forced.  This
is exactly what a history-dependent deviation can achieve against a
positional profile, since the other players' moves are already fixed
functions of the current vertex.  What is formalised: winning implies
deviation-reachability, deviation depends only on the profile at
vertices not owned by the deviator, a player who owns no vertex (or a
deterministic game) admits no profitable deviation, and equilibria
exist in the deterministic, no-player, and all-targets-contain-start
cases.

Genuine attempt (double thinking time): exhaustive check of all
two-player games on 3 vertices and all two- and three-player games
on 4 vertices with outdegree at most 2 (over 1.1 billion games),
113,000 random games on 4–8 vertices with 2–4 players, and annealed
search minimising the number of positional equilibria (best count 2,
never 0) found no game without one; no general construction was
found either.  See the folder README.
-/

namespace Nash58

variable {V P : Type*}

/-- A finite multiplayer reachability game, own explicit definition. -/
structure Game (V P : Type*) where
  owner : V → P
  succ : V → Finset V
  succ_ne : ∀ v, (succ v).Nonempty
  target : P → Finset V
  start : V

variable (G : Game V P)

namespace Game

/-- A positional profile: one chosen successor at each vertex. -/
def IsProfile (σ : V → V) : Prop := ∀ v, σ v ∈ G.succ v

/-- Player `i` wins under profile `σ`: the play from `start` visits
`target i`. -/
def Wins (σ : V → V) (i : P) : Prop := ∃ k, σ^[k] G.start ∈ G.target i

/-- One step of a unilateral deviation by `i` against profile `σ`. -/
def Step (σ : V → V) (i : P) (v w : V) : Prop :=
  (G.owner v = i ∧ w ∈ G.succ v) ∨ (G.owner v ≠ i ∧ w = σ v)

/-- Player `i` can win by deviating alone against `σ`. -/
def CanWin (σ : V → V) (i : P) : Prop :=
  ∃ t ∈ G.target i, Relation.ReflTransGen (G.Step σ i) G.start t

/-- Positional Nash equilibrium: no losing player can deviate to a win. -/
def IsNE (σ : V → V) : Prop :=
  G.IsProfile σ ∧ ∀ i, G.Wins σ i ∨ ¬ G.CanWin σ i

theorem wins_of_start_mem_target {σ : V → V} {i : P}
    (h : G.start ∈ G.target i) : G.Wins σ i :=
  ⟨0, by simpa using h⟩

/-- The profile play itself is a deviation path, so winning implies
deviation-reachability. -/
theorem canWin_of_wins {σ : V → V} {i : P} (hσ : G.IsProfile σ)
    (h : G.Wins σ i) : G.CanWin σ i := by
  obtain ⟨k, hk⟩ := h
  refine ⟨σ^[k] G.start, hk, ?_⟩
  have key : ∀ k, Relation.ReflTransGen (G.Step σ i) G.start (σ^[k] G.start) := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
        refine ih.tail ?_
        by_cases ho : G.owner (σ^[k] G.start) = i
        · exact Or.inl ⟨ho, by
            have := hσ (σ^[k] G.start)
            rwa [Function.iterate_succ_apply'] ⟩
        · exact Or.inr ⟨ho, by rw [Function.iterate_succ_apply']⟩
  exact key k

/-- Deviation-reachability depends only on the profile at vertices
not owned by the deviator. -/
theorem canWin_congr {σ τ : V → V} {i : P}
    (h : ∀ v, G.owner v ≠ i → σ v = τ v) :
    G.CanWin σ i ↔ G.CanWin τ i := by
  have hstep : G.Step σ i = G.Step τ i := by
    funext v w
    unfold Step
    by_cases ho : G.owner v = i
    · simp [ho]
    · simp [ho, h v ho]
  unfold CanWin
  rw [hstep]

/-- If every deviation step is forced to follow the profile, a
deviation win is already a profile win. -/
theorem wins_of_canWin_of_forced {σ : V → V} {i : P}
    (hforced : ∀ v w, G.Step σ i v w → w = σ v)
    (h : G.CanWin σ i) : G.Wins σ i := by
  obtain ⟨t, ht, hpath⟩ := h
  have key : ∀ t, Relation.ReflTransGen (G.Step σ i) G.start t →
      ∃ k, t = σ^[k] G.start := by
    intro t hpath
    induction hpath with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
        obtain ⟨k, rfl⟩ := ih
        exact ⟨k + 1, by
          rw [Function.iterate_succ_apply', ← hforced _ _ hstep]⟩
  obtain ⟨k, rfl⟩ := key t hpath
  exact ⟨k, ht⟩

/-- A player who owns no vertex cannot deviate profitably. -/
theorem wins_of_canWin_of_owns_none {σ : V → V} {i : P}
    (hown : ∀ v, G.owner v ≠ i) (h : G.CanWin σ i) : G.Wins σ i :=
  G.wins_of_canWin_of_forced (fun v w hw => by
    rcases hw with ⟨ho, -⟩ | ⟨-, rfl⟩
    · exact absurd ho (hown v)
    · rfl) h

/-- In a deterministic game (every successor set a singleton) no
deviation changes the play. -/
theorem wins_of_canWin_of_deterministic {σ : V → V} {i : P}
    (hσ : G.IsProfile σ)
    (hdet : ∀ v, (G.succ v).card = 1) (h : G.CanWin σ i) :
    G.Wins σ i :=
  G.wins_of_canWin_of_forced (fun v w hw => by
    rcases hw with ⟨-, hw⟩ | ⟨-, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hdet v)
      have h1 : w = a := by rw [ha] at hw; exact Finset.mem_singleton.mp hw
      have h2 : σ v = a := by
        have := hσ v; rw [ha] at this; exact Finset.mem_singleton.mp this
      rw [h1, h2]
    · rfl) h

theorem isNE_of_all_win {σ : V → V} (hσ : G.IsProfile σ)
    (h : ∀ i, G.Wins σ i) : G.IsNE σ :=
  ⟨hσ, fun i => Or.inl (h i)⟩

/-- A profile exists: choose a successor at each vertex. -/
theorem exists_profile : ∃ σ, G.IsProfile σ := by
  choose σ hσ using fun v => G.succ_ne v
  exact ⟨σ, hσ⟩

/-- Deterministic games have a positional equilibrium (the unique
profile). -/
theorem exists_isNE_of_deterministic
    (hdet : ∀ v, (G.succ v).card = 1) : ∃ σ, G.IsNE σ := by
  obtain ⟨σ, hσ⟩ := G.exists_profile
  exact ⟨σ, hσ, fun i => by
    by_cases hw : G.Wins σ i
    · exact Or.inl hw
    · exact Or.inr (fun hc => hw (G.wins_of_canWin_of_deterministic hσ hdet hc))⟩

/-- If every target contains the start vertex, every profile is an
equilibrium. -/
theorem exists_isNE_of_start_mem_all_targets
    (h : ∀ i, G.start ∈ G.target i) : ∃ σ, G.IsNE σ := by
  obtain ⟨σ, hσ⟩ := G.exists_profile
  exact ⟨σ, G.isNE_of_all_win hσ (fun i => G.wins_of_start_mem_target (h i))⟩

/-- With no players, every profile is vacuously an equilibrium. -/
theorem exists_isNE_of_isEmpty [IsEmpty P] : ∃ σ, G.IsNE σ := by
  obtain ⟨σ, hσ⟩ := G.exists_profile
  exact ⟨σ, hσ, fun i => (IsEmpty.false i).elim⟩

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ σ i, G.IsProfile σ → G.Wins σ i → G.CanWin σ i) ∧
    (∀ σ τ i, (∀ v, G.owner v ≠ i → σ v = τ v) →
      (G.CanWin σ i ↔ G.CanWin τ i)) ∧
    ((∀ v, (G.succ v).card = 1) → ∃ σ, G.IsNE σ) ∧
    ((∀ i, G.start ∈ G.target i) → ∃ σ, G.IsNE σ) :=
  ⟨fun _σ _i hσ hw => G.canWin_of_wins hσ hw,
   fun _σ _τ _i h => G.canWin_congr h,
   fun hdet => G.exists_isNE_of_deterministic hdet,
   fun h => G.exists_isNE_of_start_mem_all_targets h⟩

#print axioms Game.wins_of_start_mem_target
#print axioms Game.canWin_of_wins
#print axioms Game.canWin_congr
#print axioms Game.wins_of_canWin_of_forced
#print axioms Game.wins_of_canWin_of_owns_none
#print axioms Game.wins_of_canWin_of_deterministic
#print axioms Game.isNE_of_all_win
#print axioms Game.exists_profile
#print axioms Game.exists_isNE_of_deterministic
#print axioms Game.exists_isNE_of_start_mem_all_targets
#print axioms Game.exists_isNE_of_isEmpty
#print axioms Game.main_subcase

end Game

end Nash58
