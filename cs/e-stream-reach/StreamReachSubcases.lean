import Mathlib.Tactic

/-!
# Directed reachability in semi-streaming — subcases (non-progress)

Stated problem: is there a randomized streaming algorithm deciding
`s`–`t` reachability in an `n`-vertex directed graph with
`n · polylog n` bits of memory and `polylog n` passes over an
adversarially ordered edge stream?  Known from the statement:
`n ^ (1/3 + o(1))` passes, and a lower bound of
`Ω(log n / log log n)` passes.  This file uses its own explicit
definitions and is **not** claimed as a proof of the posed target:
no polylog-pass algorithm and no super-polylog lower bound is given.

What is proved is the elementary landscape.  Reachability is the
reflexive-transitive closure of the edge relation; it is monotone in
the edge set and reverses with the graph.  Bounded-step reachability
`ReachN E n` (at most `n` edges, padding allowed) is monotone in `n`,
concatenates with adding budgets, and agrees with reachability for
some budget — the formal shadow of a frontier-expansion pass, where
one pass over an adversarially ordered stream can be forced to add
only one layer.  In the two-layer graph where `s` points to middle
vertices selected by `a` and middle vertices selected by `b` point to
`t`, reachability holds iff some coordinate is selected by both.
That family gives the one-pass indexing lower bound: a summary state
from which every coordinate of `a` can be recovered (as the second
half of the stream can reveal any single coordinate) must take at
least `2 ^ k` values, so a `b`-bit one-pass state has `k ≤ b`.

Genuine attempt (side probes, not formalised, stream99_search.py):
frontier expansion on layered graphs needed `layers - 1` passes in
reverse stream order (79 passes at 80 layers) but 1 in forward order
and at most 10 in random order; on random DAGs reverse order needed
mean 2.47–3.10 passes.  Landmark contraction shortened exact
distance by a factor of only about 0.79–0.90 in tested cases.  No
polylog-pass algorithm and no lower bound were found.
-/

namespace StreamReachSubcases

variable {V : Type*}

/-- Reachability: reflexive-transitive closure of the edge relation. -/
def Reach (E : V → V → Prop) : V → V → Prop := Relation.ReflTransGen E

theorem reach_refl (E : V → V → Prop) (a : V) : Reach E a a :=
  Relation.ReflTransGen.refl

theorem reach_step {E : V → V → Prop} {a b : V} (h : E a b) : Reach E a b :=
  Relation.ReflTransGen.single h

theorem reach_trans {E : V → V → Prop} {a b c : V}
    (hab : Reach E a b) (hbc : Reach E b c) : Reach E a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Adding edges preserves reachability. -/
theorem reach_mono {E F : V → V → Prop} (h : ∀ a b, E a b → F a b)
    {a b : V} (hab : Reach E a b) : Reach F a b :=
  Relation.ReflTransGen.mono (fun a b hab => h a b hab) a b hab

/-- Reachability in the reversed graph is reversed reachability. -/
theorem reach_reverse {E : V → V → Prop} {a b : V} :
    Reach (fun x y => E y x) a b ↔ Reach E b a := by
  constructor
  · intro h
    induction h with
    | refl => exact reach_refl E _
    | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih
  · intro h
    induction h with
    | refl => exact reach_refl _ _
    | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih

/-- Bounded-step reachability: a path of at most `n` edges
(padding steps allowed, so the budget is monotone). -/
inductive ReachN (E : V → V → Prop) : ℕ → V → V → Prop
  | zero (a : V) : ReachN E 0 a a
  | succ {n : ℕ} {a b c : V} : ReachN E n a b → E b c → ReachN E (n + 1) a c
  | pad {n : ℕ} {a b : V} : ReachN E n a b → ReachN E (n + 1) a b

theorem reachN_mono {E : V → V → Prop} {n m : ℕ} (h : n ≤ m)
    {a b : V} (hab : ReachN E n a b) : ReachN E m a b := by
  exact Nat.le_induction hab (fun m _ ih => ReachN.pad ih) m h

theorem reach_of_reachN {E : V → V → Prop} {n : ℕ} {a b : V}
    (h : ReachN E n a b) : Reach E a b := by
  induction h with
  | zero => exact reach_refl E _
  | succ _ hstep ih => exact reach_trans ih (reach_step hstep)
  | pad _ ih => exact ih

theorem exists_reachN_of_reach {E : V → V → Prop} {a b : V}
    (h : Reach E a b) : ∃ n, ReachN E n a b := by
  induction h with
  | refl => exact ⟨0, ReachN.zero _⟩
  | tail _ hstep ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, ReachN.succ hn hstep⟩

/-- Bounded-step reachability concatenates with adding budgets:
the budget shadow of successive frontier-expansion passes. -/
theorem reachN_trans {E : V → V → Prop} {n m : ℕ} {a b c : V}
    (hab : ReachN E n a b) (hbc : ReachN E m b c) :
    ReachN E (n + m) a c := by
  induction hbc with
  | zero => simpa using hab
  | succ _ hstep ih =>
      rw [Nat.add_succ]
      exact ReachN.succ (ih hab) hstep
  | pad _ ih =>
      rw [Nat.add_succ]
      exact ReachN.pad (ih hab)

/-- The two-layer graph: source `none`, sink `some none`, middle
vertices `some (some i)`; `s` points to middles selected by `a`,
middles selected by `b` point to `t`. -/
def twoLayer {k : ℕ} (a b : Fin k → Bool) :
    Option (Option (Fin k)) → Option (Option (Fin k)) → Prop :=
  fun x y =>
    (∃ i, x = none ∧ y = some (some i) ∧ a i = true) ∨
    (∃ i, x = some (some i) ∧ y = some none ∧ b i = true)

theorem twoLayer_reach_iff {k : ℕ} (a b : Fin k → Bool) :
    Reach (twoLayer a b) none (some none) ↔
      ∃ i, a i = true ∧ b i = true := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with hEq | ⟨c, hc, hrest⟩
    · exact absurd hEq (by simp)
    · rcases hc with ⟨i, _, rfl, hai⟩ | ⟨i, hxi, _, _⟩
      · rcases Relation.ReflTransGen.cases_head hrest with hEq | ⟨d, hd, -⟩
        · exact absurd hEq (by simp)
        · rcases hd with ⟨j, hjx, _, _⟩ | ⟨j, hjx, _, hbj⟩
          · exact absurd hjx (by simp)
          · have : i = j := by
              have h2 := Option.some.inj hjx
              exact Option.some.inj h2
            subst this
            exact ⟨i, hai, hbj⟩
      · exact absurd hxi (by simp)
  · rintro ⟨i, hai, hbi⟩
    exact reach_trans
      (reach_step (Or.inl ⟨i, rfl, rfl, hai⟩))
      (reach_step (Or.inr ⟨i, rfl, rfl, hbi⟩))

/-- One-pass indexing lower bound: a summary of the first half of the
stream from which every coordinate of `a` can be recovered — as the
second half can reveal any single coordinate `i` and then `s`–`t`
reachability in the two-layer graph reads off `a i` — must be
injective, hence takes at least `2 ^ k` values. -/
theorem enc_injective {k : ℕ} {σ : Type*}
    (enc : (Fin k → Bool) → σ) (dec : σ → Fin k → Bool)
    (h : ∀ a i, dec (enc a) i = a i) : Function.Injective enc := by
  intro a a' haa
  funext i
  rw [← h a i, ← h a' i, haa]

theorem card_state_ge {k : ℕ} {σ : Type*} [Fintype σ]
    (enc : (Fin k → Bool) → σ) (dec : σ → Fin k → Bool)
    (h : ∀ a i, dec (enc a) i = a i) :
    2 ^ k ≤ Fintype.card σ := by
  have hle := Fintype.card_le_of_injective enc (enc_injective enc dec h)
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  rwa [hcard] at hle

/-- A `b`-bit one-pass state (`card σ ≤ 2 ^ b`) forces `k ≤ b`. -/
theorem le_bits_of_card_le {k b : ℕ} {σ : Type*} [Fintype σ]
    (enc : (Fin k → Bool) → σ) (dec : σ → Fin k → Bool)
    (h : ∀ a i, dec (enc a) i = a i)
    (hcard : Fintype.card σ ≤ 2 ^ b) : k ≤ b := by
  have hle : 2 ^ k ≤ 2 ^ b := le_trans (card_state_ge enc dec h) hcard
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp hle

theorem main_subcase {k b : ℕ} {σ : Type*} [Fintype σ]
    (enc : (Fin k → Bool) → σ) (dec : σ → Fin k → Bool)
    (h : ∀ a i, dec (enc a) i = a i)
    (hcard : Fintype.card σ ≤ 2 ^ b)
    {E : V → V → Prop} {s t : V} (hst : Reach E s t) :
    k ≤ b ∧ ∃ n, ReachN E n s t ∧ (Reach E t s →
      Reach (fun x y => E y x) s t) :=
  ⟨le_bits_of_card_le enc dec h hcard, by
    obtain ⟨n, hn⟩ := exists_reachN_of_reach hst
    exact ⟨n, hn, fun hts => reach_reverse.mpr hts⟩⟩

#print axioms reach_refl
#print axioms reach_step
#print axioms reach_trans
#print axioms reach_mono
#print axioms reach_reverse
#print axioms reachN_mono
#print axioms reach_of_reachN
#print axioms exists_reachN_of_reach
#print axioms reachN_trans
#print axioms twoLayer_reach_iff
#print axioms enc_injective
#print axioms card_state_ge
#print axioms le_bits_of_card_le
#print axioms main_subcase

end StreamReachSubcases
