import Mathlib.Tactic

/-!
# PAC learning DFAs under the uniform distribution — subcases (non-progress)

Stated problem: PAC learning of finite automata under the uniform
distribution.  This file uses its own explicit definitions and is
**not** claimed as a proof of the posed target: no learning
algorithm, sample-complexity bound for the uniform distribution, or
hardness result is given.

What is proved is the elementary landscape around the finite
hypothesis class.  A DFA with `n` states over a finite alphabet `σ`
is a start state, a transition function and an accept predicate;
running a word is a left fold, and running a concatenation splits.
State equivalence (same acceptance on every continuation) is an
equivalence relation preserved by transitions, and two states are
inequivalent iff some continuation distinguishes them.  Strings
pairwise distinguished by some continuation reach pairwise distinct
states, so there are at most `n` of them — the Myhill–Nerode shadow
bounding the size of a minimal DFA.  The class of `n`-state DFAs is
finite with exactly `n * n ^ (n * |σ|) * 2 ^ n` members, so on `m`
examples it realises at most that many labellings; once
`2 ^ m` exceeds the class size some labelling of `m` examples is
unrealisable by any `n`-state DFA, the counting fact behind
finite-class sample-complexity bounds.

Genuine attempt (side probes, not formalised,
pacdfa100_search.py): naive RPNI-style greedy state merging from
uniform random examples generalised poorly (mean test error
0.18--0.30 at 50--200 examples for 4--6-state targets, hypotheses
with 58--140 states); finite-class counting gives
`log |H| = 13.9 / 38.8 / 99.8` at `n = 4 / 8 / 16` binary states.
No polynomial-time PAC learner and no hardness gap were found.
-/

namespace PacDfaSubcases

variable {σ : Type*} {n : ℕ}

/-- A DFA with `n` states over alphabet `σ`. -/
structure DFA (σ : Type*) (n : ℕ) where
  start : Fin n
  step : Fin n → σ → Fin n
  accept : Fin n → Bool

namespace DFA

/-- Run a word from a given state. -/
def runFrom (M : DFA σ n) (q : Fin n) (w : List σ) : Fin n :=
  w.foldl M.step q

/-- Run a word from the start state. -/
def run (M : DFA σ n) (w : List σ) : Fin n :=
  M.runFrom M.start w

/-- Whether the DFA accepts a word. -/
def accepts (M : DFA σ n) (w : List σ) : Bool :=
  M.accept (M.run w)

theorem runFrom_nil (M : DFA σ n) (q : Fin n) : M.runFrom q [] = q := rfl

theorem runFrom_cons (M : DFA σ n) (q : Fin n) (a : σ) (w : List σ) :
    M.runFrom q (a :: w) = M.runFrom (M.step q a) w := rfl

/-- Running a concatenation splits at the boundary. -/
theorem runFrom_append (M : DFA σ n) (q : Fin n) (u v : List σ) :
    M.runFrom q (u ++ v) = M.runFrom (M.runFrom q u) v := by
  simp [runFrom, List.foldl_append]

theorem run_append (M : DFA σ n) (u v : List σ) :
    M.run (u ++ v) = M.runFrom (M.run u) v :=
  M.runFrom_append M.start u v

/-- State equivalence: same acceptance on every continuation. -/
def StateEquiv (M : DFA σ n) (p q : Fin n) : Prop :=
  ∀ w : List σ, M.accept (M.runFrom p w) = M.accept (M.runFrom q w)

theorem stateEquiv_refl (M : DFA σ n) (p : Fin n) : M.StateEquiv p p :=
  fun _ => rfl

theorem stateEquiv_symm {M : DFA σ n} {p q : Fin n}
    (h : M.StateEquiv p q) : M.StateEquiv q p :=
  fun w => (h w).symm

theorem stateEquiv_trans {M : DFA σ n} {p q r : Fin n}
    (hpq : M.StateEquiv p q) (hqr : M.StateEquiv q r) : M.StateEquiv p r :=
  fun w => (hpq w).trans (hqr w)

/-- Equivalent states agree on acceptance. -/
theorem accept_eq_of_stateEquiv {M : DFA σ n} {p q : Fin n}
    (h : M.StateEquiv p q) : M.accept p = M.accept q := h []

/-- Transitions preserve state equivalence. -/
theorem stateEquiv_step {M : DFA σ n} {p q : Fin n} (h : M.StateEquiv p q)
    (a : σ) : M.StateEquiv (M.step p a) (M.step q a) :=
  fun w => h (a :: w)

/-- Two states are inequivalent iff some continuation distinguishes them. -/
theorem not_stateEquiv_iff {M : DFA σ n} {p q : Fin n} :
    ¬ M.StateEquiv p q ↔
      ∃ w : List σ, M.accept (M.runFrom p w) ≠ M.accept (M.runFrom q w) := by
  simp [StateEquiv]

/-- Strings reaching the same state agree on every continuation. -/
theorem accepts_append_eq_of_run_eq {M : DFA σ n} {u v : List σ}
    (h : M.run u = M.run v) (w : List σ) :
    M.accepts (u ++ w) = M.accepts (v ++ w) := by
  simp [accepts, M.run_append, h]

/-- Pairwise continuation-distinguished strings number at most `n`:
they reach pairwise distinct states (Myhill–Nerode shadow). -/
theorem card_le_of_pairwise_distinguished (M : DFA σ n)
    (s : Finset (List σ))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ∃ w : List σ, M.accepts (u ++ w) ≠ M.accepts (v ++ w)) :
    s.card ≤ n := by
  have hinj : Set.InjOn M.run s := by
    intro u hu v hv huv
    by_contra hne
    obtain ⟨w, hw⟩ := h u hu v hv hne
    exact hw (M.accepts_append_eq_of_run_eq huv w)
  calc s.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn M.run (fun u _ => Finset.mem_univ _)
          hinj
    _ = n := by simp

/-- DFAs are triples: start, transition, accept. -/
def equivTriple : DFA σ n ≃ Fin n × (Fin n → σ → Fin n) × (Fin n → Bool) where
  toFun M := (M.start, M.step, M.accept)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv M := by cases M; rfl
  right_inv t := by cases t with | mk a t => cases t; rfl

noncomputable instance [Fintype σ] : Fintype (DFA σ n) :=
  letI : DecidableEq σ := Classical.decEq σ
  Fintype.ofEquiv _ equivTriple.symm

noncomputable instance : DecidableEq (DFA σ n) := Classical.decEq _

/-- The class of `n`-state DFAs over a finite alphabet is finite,
with the expected exact count. -/
theorem card_dfa [Fintype σ] :
    Fintype.card (DFA σ n) =
      n * n ^ (n * Fintype.card σ) * 2 ^ n := by
  classical
  rw [Fintype.card_congr equivTriple]
  have hpow : (n ^ Fintype.card σ) ^ n = n ^ (n * Fintype.card σ) := by
    rw [← pow_mul, Nat.mul_comm]
  simp [hpow, mul_assoc]

/-- On `m` examples, `n`-state DFAs realise at most
`n * n ^ (n * |σ|) * 2 ^ n` labellings. -/
theorem card_labellings_le [Fintype σ] (m : ℕ) (ex : Fin m → List σ) :
    (Finset.univ.image
      (fun M : DFA σ n => fun i => M.accepts (ex i))).card ≤
      n * n ^ (n * Fintype.card σ) * 2 ^ n := by
  calc (Finset.univ.image
        (fun M : DFA σ n => fun i => M.accepts (ex i))).card
      ≤ Fintype.card (DFA σ n) := by
        rw [← Finset.card_univ]
        exact Finset.card_image_le
    _ = n * n ^ (n * Fintype.card σ) * 2 ^ n := card_dfa

/-- Once `2 ^ m` exceeds the class size, some labelling of `m`
examples is unrealisable by any `n`-state DFA. -/
theorem exists_unrealisable_labelling [Fintype σ] (m : ℕ)
    (ex : Fin m → List σ)
    (h : n * n ^ (n * Fintype.card σ) * 2 ^ n < 2 ^ m) :
    ∃ lab : Fin m → Bool,
      ∀ M : DFA σ n, ∃ i, M.accepts (ex i) ≠ lab i := by
  by_contra hcon
  push Not at hcon
  have hsurj : Function.Surjective
      (fun M : DFA σ n => fun i => M.accepts (ex i)) := by
    intro lab
    obtain ⟨M, hM⟩ := hcon lab
    exact ⟨M, funext fun i => hM i⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [card_dfa] at hle
  simp at hle
  omega

/-- Agreement on every word of length at most `ℓ` in particular
gives agreement on each such word; a distinguishing word for two
DFAs can be taken to be a shortest one. -/
theorem exists_shortest_distinguishing {M N : DFA σ n}
    (h : ∃ w : List σ, M.accepts w ≠ N.accepts w) :
    ∃ w : List σ, M.accepts w ≠ N.accepts w ∧
      ∀ v : List σ, v.length < w.length → M.accepts v = N.accepts v := by
  classical
  obtain ⟨w₀, hw₀⟩ := h
  have hne : ∃ k, ∃ w : List σ, w.length = k ∧ M.accepts w ≠ N.accepts w :=
    ⟨w₀.length, w₀, rfl, hw₀⟩
  obtain ⟨w, hwlen, hw⟩ := Nat.find_spec hne
  refine ⟨w, hw, fun v hv => ?_⟩
  by_contra hne2
  have hle := Nat.find_min' hne ⟨v, rfl, hne2⟩
  omega

end DFA

/-- Main subcase bundle, explicitly non-progress. -/
theorem main_subcase [Fintype σ] (M : DFA σ n) :
    (∀ u v : List σ, M.run (u ++ v) = M.runFrom (M.run u) v) ∧
    (∀ s : Finset (List σ),
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v →
        ∃ w : List σ, M.accepts (u ++ w) ≠ M.accepts (v ++ w)) →
      s.card ≤ n) ∧
    Fintype.card (DFA σ n) = n * n ^ (n * Fintype.card σ) * 2 ^ n :=
  ⟨fun u v => M.run_append u v,
   fun s hs => M.card_le_of_pairwise_distinguished s hs,
   DFA.card_dfa⟩

end PacDfaSubcases

#print axioms PacDfaSubcases.DFA.runFrom_append
#print axioms PacDfaSubcases.DFA.stateEquiv_step
#print axioms PacDfaSubcases.DFA.not_stateEquiv_iff
#print axioms PacDfaSubcases.DFA.card_le_of_pairwise_distinguished
#print axioms PacDfaSubcases.DFA.card_dfa
#print axioms PacDfaSubcases.DFA.card_labellings_le
#print axioms PacDfaSubcases.DFA.exists_unrealisable_labelling
#print axioms PacDfaSubcases.DFA.exists_shortest_distinguishing
#print axioms PacDfaSubcases.main_subcase
