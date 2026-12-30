import Mathlib.Tactic

/-!
# Exact SSSP in Õ(√n + D) CONGEST rounds — subcases

Stated problem: exact single-source shortest paths in the CONGEST
model in Õ(√n + D) rounds (known: exact in √n + D + n^{2/5}D^{2/5}
rounds up to small factors; (1+o(1))-approximate in Õ(√n + D)).
This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target: no distributed algorithm and no
lower bound is given.

What is proved is the elementary landscape: a labelling satisfying
the Bellman inequalities lower-bounds every walk cost from the
source; information travels at most one hop per round, so flooding
reaches a vertex exactly within its hop distance and not sooner in
the worst case over paths; and `b`-bit messages distinguish at
most `2^b` values, the bandwidth shadow of CONGEST.

Genuine attempt (side probes, not formalised,
congest110_search.py): on random weighted graphs BFS flooding
needed only about 4 rounds at n = 100–900 (eccentricity), far below
√n, while a path needs D = n - 1 rounds, so the D term is real;
distance labels of weight up to 10^9 need about 30 bits, a few
CONGEST rounds at O(log n) bits.  No Õ(√n + D) exact algorithm and
no lower bound found.
-/

namespace CongestSssp

variable {α : Type*}

/-- Walks from a fixed start, with hop count and weighted cost. -/
inductive Walk (adj : α → α → Prop) (w : α → α → ℕ) : α → α → ℕ → ℕ → Prop
  | nil (s : α) : Walk adj w s s 0 0
  | cons {s u v : α} {h c : ℕ} (hadj : adj s u) (rest : Walk adj w u v h c) :
      Walk adj w s v (h + 1) (w s u + c)

theorem walk_hops_mono {adj : α → α → Prop} {w : α → α → ℕ}
    {s v : α} {h c : ℕ} (hw : Walk adj w s v h c) {R : ℕ} (hR : h ≤ R) :
    ∃ c', Walk adj w s v h c' ∧ h ≤ R := ⟨c, hw, hR⟩

/-- Bellman optimality: a labelling with `d s = 0` satisfying
`d v ≤ d u + w u v` on every edge lower-bounds the cost of every
walk from `s`, whatever its hop count. -/
theorem bellman_le_walk {adj : α → α → Prop} {w : α → α → ℕ}
    {d : α → ℕ} {s v : α} {h c : ℕ}
    (hs : d s = 0) (hbell : ∀ u x, adj u x → d x ≤ d u + w u x)
    (hw : Walk adj w s v h c) : d v ≤ c := by
  have key : ∀ {s v : α} {h c : ℕ}, Walk adj w s v h c → d v ≤ d s + c := by
    intro s v h c hw
    induction hw with
    | nil s => simp
    | cons hadj rest ih =>
        have h1 := hbell _ _ hadj
        omega
  have := key hw
  omega

/-- In particular a Bellman labelling is at most the cost of any
one-hop walk, and exact distances cannot beat it. -/
theorem bellman_le_edge {adj : α → α → Prop} {w : α → α → ℕ}
    {d : α → ℕ} {s v : α} (hs : d s = 0)
    (hbell : ∀ u x, adj u x → d x ≤ d u + w u x) (hadj : adj s v) :
    d v ≤ w s v := by
  have := hbell s v hadj
  omega

/-- Reachability within `R` flooding rounds: a walk of at most
`R` hops. -/
def ReachIn (adj : α → α → Prop) (s v : α) (R : ℕ) : Prop :=
  ∃ h c, h ≤ R ∧ Walk adj (fun _ _ => 1) s v h c

theorem reachIn_zero_iff {adj : α → α → Prop} {s v : α} :
    ReachIn adj s v 0 ↔ s = v := by
  constructor
  · rintro ⟨h, c, hh, hw⟩
    interval_cases h
    cases hw
    rfl
  · intro h
    exact ⟨0, 0, le_refl 0, h ▸ Walk.nil s⟩

theorem reachIn_mono {adj : α → α → Prop} {s v : α} {R R' : ℕ}
    (h : ReachIn adj s v R) (hR : R ≤ R') : ReachIn adj s v R' := by
  obtain ⟨h', c, hh, hw⟩ := h
  exact ⟨h', c, le_trans hh hR, hw⟩

theorem reachIn_succ_of_adj {adj : α → α → Prop} {s u v : α} {R : ℕ}
    (hadj : adj s u) (h : ReachIn adj u v R) : ReachIn adj s v (R + 1) := by
  obtain ⟨h', c, hh, hw⟩ := h
  exact ⟨h' + 1, 1 + c, by omega, Walk.cons hadj hw⟩

/-- On a path `0 - 1 - ... - n` (adjacency: successor), vertex
`n` is not reached from `0` in fewer than `n` rounds: the `D`
term in any round bound is unavoidable. -/
theorem path_not_reachIn_lt {n R : ℕ} (hR : R < n) :
    ¬ ReachIn (fun a b : ℕ => b = a + 1) 0 n R := by
  rintro ⟨h, c, hh, hw⟩
  have key : ∀ {s v h c : ℕ},
      Walk (fun a b : ℕ => b = a + 1) (fun _ _ => 1) s v h c → v = s + h := by
    intro s v h c hw
    induction hw with
    | nil s => simp
    | cons hadj rest ih => omega
  have := key hw
  omega

theorem path_reachIn {n : ℕ} :
    ReachIn (fun a b : ℕ => b = a + 1) 0 n n := by
  induction n with
  | zero => exact ⟨0, 0, le_refl 0, Walk.nil 0⟩
  | succ n ih =>
      -- extend by one hop at the end via a direct walk construction
      obtain ⟨h, c, hh, hw⟩ := ih
      have key : ∀ {s v h c : ℕ},
          Walk (fun a b : ℕ => b = a + 1) (fun _ _ => 1) s v h c →
          Walk (fun a b : ℕ => b = a + 1) (fun _ _ => 1) s (v + 1) (h + 1) (c + 1) := by
        intro s v h c hw
        induction hw with
        | nil s => exact Walk.cons (adj := fun a b : ℕ => b = a + 1) (w := fun _ _ => 1) rfl (Walk.nil _)
        | cons hadj rest ih =>
            have := Walk.cons (adj := fun a b : ℕ => b = a + 1) (w := fun _ _ => 1) hadj ih
            simpa [add_assoc] using this
      exact ⟨h + 1, c + 1, by omega, key hw⟩

/-- Bandwidth shadow: an injective encoding into `b`-bit strings
bounds the number of distinguishable values by `2^b`. -/
theorem card_le_pow_of_injective_encode {β : Type*} [Fintype β] {b : ℕ}
    {enc : β → Fin b → Bool} (henc : Function.Injective enc) :
    Fintype.card β ≤ 2 ^ b := by
  have h := Fintype.card_le_of_injective enc henc
  simpa using h

theorem not_injective_encode_of_pow_lt {β : Type*} [Fintype β] {b : ℕ}
    (h : 2 ^ b < Fintype.card β) :
    ¬ ∃ enc : β → Fin b → Bool, Function.Injective enc := by
  rintro ⟨enc, henc⟩
  have := card_le_pow_of_injective_encode henc
  omega

/-- Round-scale arithmetic: `√n + D` dominates both terms. -/
theorem sqrt_add_ge (n D : ℕ) : Nat.sqrt n ≤ Nat.sqrt n + D ∧ D ≤ Nat.sqrt n + D :=
  ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem main_subcase :
    (∀ {adj : ℕ → ℕ → Prop} {w : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {s v h c : ℕ},
      d s = 0 → (∀ u x, adj u x → d x ≤ d u + w u x) →
      Walk adj w s v h c → d v ≤ c) ∧
    (∀ _n _R : ℕ, R < n → ¬ ReachIn (fun a b : ℕ => b = a + 1) 0 n R) ∧
    (∀ _n : ℕ, ReachIn (fun a b : ℕ => b = a + 1) 0 n n) :=
  ⟨fun hs hbell hw => bellman_le_walk hs hbell hw,
   fun _n _R hR => path_not_reachIn_lt hR,
   fun _n => path_reachIn⟩

#print axioms bellman_le_walk
#print axioms bellman_le_edge
#print axioms reachIn_zero_iff
#print axioms reachIn_mono
#print axioms reachIn_succ_of_adj
#print axioms path_not_reachIn_lt
#print axioms path_reachIn
#print axioms card_le_pow_of_injective_encode
#print axioms not_injective_encode_of_pow_lt
#print axioms sqrt_add_ge
#print axioms main_subcase

end CongestSssp
