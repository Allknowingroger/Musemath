import Mathlib.Tactic

/-!
# e-lis-stream — subcases (explicitly non-progress)

Stated problem: is there a randomized one-pass streaming algorithm
using polylog(n) bits that, on every length-n sequence over {1..n},
outputs with probability ≥ 2/3 a value between L/2 and L, where L is
the length of the longest increasing subsequence?  Deterministic
constant-factor approximation needs Θ̃(√n) space; randomized lower
bounds are only Ω(log² n)-type.  An answer is a polylog-space
randomized algorithm or an n^{Ω(1)} randomized space lower bound.
This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target: the randomized question is
untouched.

Genuine attempt (double thinking time): exact distinguishability
cliques for deterministic 2-approximation on short prefixes
(length = alphabet = 3 and 4) have size only 2, so that route gives
no useful lower bound at accessible sizes (a larger run was killed
incomplete and a rerun timed out, disclosed in the folder README);
reservoir-sampling estimators were simulated on increasing,
block-decreasing, random and decreasing inputs and lose a
polynomial factor on random inputs; distinct patience-sorting
profiles of all permutations number 64, 128, 256 for n = 7, 8, 9.
No polylog algorithm and no polynomial lower bound was found.

Proved subcases, explicitly non-progress:

* `lis_le_length`, `lis_eq_length_of_pairwise`, `lis_range`,
  `one_le_lis_of_ne_nil`, `lis_append_ge_left/right`: basic bounds
  for the longest strictly increasing subsequence length;
* `state_ne_of_two_mul_lt`: a deterministic streaming state that
  determines a 2-approximation output for every suffix must
  distinguish two prefixes some suffix separates by a factor > 2;
* `state_range_pow_three_injective`: hence such a state function is
  injective on the prefixes `range (3^k)`, a logarithmic-size
  fooling family (far from the known bounds).
-/

namespace Lis53

/-- Length of the longest strictly increasing subsequence, as the
maximum length of a pairwise-increasing sublist. -/
def lis (l : List ℕ) : ℕ :=
  ((l.sublists.filter fun s => s.Pairwise (· < ·)).map List.length).foldr max 0

theorem le_foldr_max_of_mem {a : ℕ} {l : List ℕ} (h : a ∈ l) :
    a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem foldr_max_le_of_forall {k : ℕ} {l : List ℕ}
    (h : ∀ a ∈ l, a ≤ k) : l.foldr max 0 ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b t ih =>
    simp only [List.foldr_cons]
    exact max_le (h b List.mem_cons_self)
      (ih fun a ha => h a (List.mem_cons_of_mem b ha))

theorem le_lis_of_sublist_pairwise {s l : List ℕ}
    (hsub : List.Sublist s l) (hpair : s.Pairwise (· < ·)) :
    s.length ≤ lis l := by
  apply le_foldr_max_of_mem
  simp only [List.mem_map, List.mem_filter]
  exact ⟨s, ⟨List.mem_sublists.mpr hsub, by simpa using hpair⟩, rfl⟩

theorem lis_le_of_forall {k : ℕ} {l : List ℕ}
    (h : ∀ s : List ℕ, List.Sublist s l → s.Pairwise (· < ·) → s.length ≤ k) :
    lis l ≤ k := by
  apply foldr_max_le_of_forall
  intro a ha
  simp only [List.mem_map, List.mem_filter] at ha
  obtain ⟨s, ⟨hsub, hpair⟩, rfl⟩ := ha
  exact h s (List.mem_sublists.mp hsub) (by simpa using hpair)

theorem lis_le_length (l : List ℕ) : lis l ≤ l.length :=
  lis_le_of_forall fun _ hsub _ => hsub.length_le

theorem lis_eq_length_of_pairwise {l : List ℕ}
    (h : l.Pairwise (· < ·)) : lis l = l.length :=
  le_antisymm (lis_le_length l)
    (le_lis_of_sublist_pairwise (List.Sublist.refl l) h)

theorem lis_range (n : ℕ) : lis (List.range n) = n := by
  rw [lis_eq_length_of_pairwise List.pairwise_lt_range, List.length_range]

theorem one_le_lis_of_ne_nil {l : List ℕ} (h : l ≠ []) : 1 ≤ lis l := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  have := le_lis_of_sublist_pairwise (s := [a]) (l := a :: t)
    (by simp) (by simp)
  simpa using this

theorem lis_append_ge_left (a b : List ℕ) : lis a ≤ lis (a ++ b) := by
  apply lis_le_of_forall
  intro s hsub hpair
  exact le_lis_of_sublist_pairwise
    (hsub.trans (List.sublist_append_left a b)) hpair

theorem lis_append_ge_right (a b : List ℕ) : lis b ≤ lis (a ++ b) := by
  apply lis_le_of_forall
  intro s hsub hpair
  exact le_lis_of_sublist_pairwise
    (hsub.trans (List.sublist_append_right a b)) hpair

/-- A deterministic streaming state determining a 2-approximation
output for every suffix must distinguish prefixes that some suffix
separates by a factor greater than two. -/
theorem state_ne_of_two_mul_lt {State : Type}
    (state : List ℕ → State) (out : State → List ℕ → ℕ)
    (happrox : ∀ p s : List ℕ,
      lis (p ++ s) ≤ 2 * out (state p) s ∧ out (state p) s ≤ lis (p ++ s))
    {p q s : List ℕ} (h : 2 * lis (q ++ s) < lis (p ++ s)) :
    state p ≠ state q := by
  intro heq
  obtain ⟨h1, h2⟩ := happrox p s
  obtain ⟨h3, h4⟩ := happrox q s
  rw [heq] at h1 h2
  omega

/-- The prefixes `range (3^k)` are pairwise distinguished by any
such deterministic streaming state: a logarithmic fooling family. -/
theorem state_range_pow_three_injective {State : Type}
    (state : List ℕ → State) (out : State → List ℕ → ℕ)
    (happrox : ∀ p s : List ℕ,
      lis (p ++ s) ≤ 2 * out (state p) s ∧ out (state p) s ≤ lis (p ++ s)) :
    Function.Injective fun k : ℕ => state (List.range (3 ^ k)) := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j with H
  · exact H hij.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  have hsep : 2 * lis (List.range (3 ^ i) ++ []) <
      lis (List.range (3 ^ j) ++ []) := by
    simp only [List.append_nil, lis_range]
    have h1 : 3 ^ i * 3 ≤ 3 ^ j := by
      calc 3 ^ i * 3 = 3 ^ (i + 1) := by rw [pow_succ]
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
    have h2 : 0 < 3 ^ i := pow_pos (by norm_num) i
    omega
  exact state_ne_of_two_mul_lt state out happrox hsep hij.symm

theorem main_subcase :
    (∀ n : ℕ, lis (List.range n) = n) ∧
    (∀ a b : List ℕ, lis a ≤ lis (a ++ b) ∧ lis b ≤ lis (a ++ b)) ∧
    ∀ {State : Type} (state : List ℕ → State) (out : State → List ℕ → ℕ),
      (∀ p s : List ℕ, lis (p ++ s) ≤ 2 * out (state p) s ∧
        out (state p) s ≤ lis (p ++ s)) →
      Function.Injective fun k : ℕ => state (List.range (3 ^ k)) :=
  ⟨lis_range, fun a b => ⟨lis_append_ge_left a b, lis_append_ge_right a b⟩,
   fun state out h => state_range_pow_three_injective state out h⟩

#print axioms lis_range
#print axioms one_le_lis_of_ne_nil
#print axioms lis_append_ge_left
#print axioms state_ne_of_two_mul_lt
#print axioms state_range_pow_three_injective
#print axioms main_subcase

end Lis53
