import OMAReductions.R_oeis_a372078_R1
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a372078.R1.H1: hypothesis H1 of
-- reduction oeis-a372078.R1
-- Credit: @Allknowingroger
--
-- # Left to Solve step oeis-a372078.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a372078.R1`: for every `p ≤ 157`,
-- `predecessorCondition p` holds if and only if
-- `p` is one of `5, 13, 17, 29, 41, 43, 47, 59,
-- 67, 97, 157`. Here `a` is the greedy sequence
-- starting `1, 2, 3` whose next term is the least
-- positive integer not used before, coprime to
-- the previous term, and sharing a common factor
-- with some earlier term; and
-- `predecessorCondition p` says `p` is prime,
-- `3 < p`, and at the first index `n` with
-- `p ∣ a n`, the predecessor `a (n - 1)` is even
-- and not divisible by `3`. The other hypothesis
-- (`H2`, that no `p > 157` satisfies
-- `predecessorCondition`) is not proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a372078.R1.H1
-- Source sequence: https://oeis.org/A372078
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `next`, `L` and `a` are the
-- upstream definitions used directly below,
-- `predecessorCondition` and
-- `reported` are as replicated below, and `H1`
-- is `∀ p : ℕ, p ≤ 157 →
-- (predecessorCondition p ↔ p ∈ reported)`
-- (statement `sorry` count 1, only statement
-- `main`; reductions `sorry` count 0).
--
-- Proof: an explicit table of the first 333
-- terms (found by direct search; every prime
-- `p ≤ 157` first divides some term by index
-- 333). Each greedy step is checked by kernel
-- `decide`: membership in the prefix via a
-- bitmask, and sharing a factor with the earlier
-- terms via coprimality with their product. A
-- final kernel check over `p ≤ 157` compares
-- the predecessor condition at table indices
-- with the reported list.
--
-- Duplicate status:
-- `proofs/oeis-a372078.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 10871 chars,
-- `sorry` count 0); exact-title pull requests
-- #214753 and #223500 are closed, and open
-- batch pull requests #193710 and #186753
-- include this step (title/state/author only,
-- bodies filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports, doc comments and
-- `main`/`H1`/`H2` types, and reduction theorem
-- names only; the reduction definition block
-- for its reference sequence also printed its
-- termination proof lines (`all_goals` with
-- `exact`/`omega`) — seen, not used. No
-- upstream proof, pull request or reduction
-- proof body was read, and no code was copied.
-- This is our own proof, not a claim to a new
-- upstream solution.

namespace OeisA372078H1

open OMA.S_oeis_a372078 (next L a)

def predecessorCondition (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ∃ n, 0 < n ∧ p ∣ a n ∧
    (∀ i, 0 < i → i < n → ¬p ∣ a i) ∧
    2 ∣ a (n - 1) ∧ ¬3 ∣ a (n - 1)

def reported : Set ℕ :=
  (({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ) : Set ℕ)

def reportedList : List ℕ := [5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157]

def table : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24, 55, 26, 33, 28, 45, 32, 51, 38, 17, 19, 30, 77, 34, 57, 40, 63, 44, 65, 36, 85, 42, 95, 46, 75, 23, 48, 91, 50, 69, 52, 81, 56, 87, 62, 29, 31, 54, 115, 58, 93, 64, 99, 68, 105, 74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80, 41, 78, 133, 82, 129, 88, 43, 84, 143, 86, 135, 92, 141, 98, 47, 90, 161, 94, 145, 96, 155, 102, 169, 100, 147, 104, 153, 106, 165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116, 177, 122, 59, 61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126, 205, 132, 215, 134, 195, 142, 207, 71, 138, 209, 140, 213, 146, 217, 73, 144, 221, 148, 219, 152, 225, 154, 235, 156, 245, 158, 231, 79, 150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170, 249, 172, 255, 176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267, 184, 273, 188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285, 202, 297, 101, 198, 301, 200, 303, 206, 305, 103, 204, 319, 208, 309, 212, 315, 214, 323, 107, 210, 341, 216, 325, 218, 321, 109, 220, 327, 224, 333, 226, 329, 113, 222, 335, 228, 343, 230, 339, 232, 345, 236, 351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246, 377, 250, 369, 254, 375, 127, 252, 391, 256, 381, 260, 387, 262, 385, 131, 258, 395, 264, 403, 266, 393, 268, 399, 272, 405, 274, 407, 137, 270, 413, 276, 415, 278, 411, 139, 280, 417, 284, 423, 286, 425, 282, 427, 288, 437, 290, 429, 292, 435, 296, 441, 298, 445, 149, 294, 451, 300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471]

def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| maskOf xs

def checkStep (k : ℕ) : Bool :=
  let pref := table.take (k + 3)
  let prev := table.getD (k + 2) 0
  let t := table.getD (k + 3) 0
  let U := maskOf pref
  let P := pref.dropLast.prod
  decide (0 < t) && !(U.testBit t) && (Nat.gcd t prev == 1) &&
    (Nat.gcd t P != 1) &&
    (List.range t).all (fun m =>
      m == 0 || U.testBit m || (Nat.gcd m prev != 1) || (Nat.gcd m P == 1))

def checkAll : Bool := (List.range 330).all checkStep

theorem checkAll_true : checkAll = true := by decide +kernel

def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || (p % d != 0))

def condAt (p i : ℕ) : Bool :=
  decide (3 < p) && decide (p ∣ table.getD i 0) &&
    decide (2 ∣ (if i = 0 then 1 else table.getD (i - 1) 0)) &&
    decide (¬ 3 ∣ (if i = 0 then 1 else table.getD (i - 1) 0)) &&
    (List.range i).all (fun j => !(decide (p ∣ table.getD j 0)))

def checkFinal : Bool :=
  (List.range 158).all (fun p =>
    !(primeB p) ||
      (((List.range 333).any (fun i => decide (p ∣ table.getD i 0))) &&
        (((List.range 333).any (fun i => condAt p i)) ==
          decide (p ∈ reportedList))))

theorem checkFinal_true : checkFinal = true := by decide +kernel

theorem table_length : table.length = 333 := by decide +kernel

theorem testBit_maskOf (l : List ℕ) (m : ℕ) :
    (maskOf l).testBit m = decide (m ∈ l) := by
  induction l with
  | nil => simp [maskOf]
  | cons x xs ih =>
    by_cases h : m = x
    · subst h; simp [maskOf]
    · have h2 : x ≠ m := fun hh => h hh.symm
      simp [maskOf, Nat.testBit_two_pow_of_ne h2, ih, h]

theorem primeB_iff {p : ℕ} : primeB p = true ↔ p.Prime := by
  unfold primeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    obtain ⟨d, hdvd, hd2, hdlt⟩ :=
      (Nat.not_prime_iff_exists_dvd_lt h2).mp hnp
    have := hall d hdlt
    rcases this with h | h
    · omega
    · exact h (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · omega


theorem getD_eq_getElem {l : List ℕ} {i : ℕ} (h : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem pref_length {k : ℕ} (hk : k < 330) :
    (table.take (k + 3)).length = k + 3 := by
  rw [List.length_take, table_length]
  omega

theorem prev_eq_getLast {k : ℕ} (hk : k < 330) :
    table.getD (k + 2) 0 =
      (table.take (k + 3)).getLast (by
        have hlen := pref_length hk
        intro hnil
        rw [hnil] at hlen
        simp at hlen) := by
  rw [getD_eq_getElem (by rw [table_length]; omega)]
  simp only [List.getLast_eq_getElem, pref_length hk]
  have h1 : k + 3 - 1 = k + 2 := by omega
  simp only [h1, List.getElem_take]

theorem reverse_pref {k : ℕ} (hk : k < 330) :
    (table.take (k + 3)).reverse =
      table.getD (k + 2) 0 :: (table.take (k + 3)).dropLast.reverse := by
  have hne : table.take (k + 3) ≠ [] := by
    intro h
    have := pref_length hk
    rw [h] at this
    simp at this
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  simp [List.reverse_append, ← prev_eq_getLast hk]

theorem checkStep_components {k : ℕ} (hk : k < 330) :
    0 < table.getD (k + 3) 0 ∧
    ¬ (maskOf (table.take (k + 3))).testBit (table.getD (k + 3) 0) ∧
    Nat.gcd (table.getD (k + 3) 0) (table.getD (k + 2) 0) = 1 ∧
    Nat.gcd (table.getD (k + 3) 0) (table.take (k + 3)).dropLast.prod ≠ 1 ∧
    ∀ m, m < table.getD (k + 3) 0 →
      m = 0 ∨ (maskOf (table.take (k + 3))).testBit m = true ∨
        Nat.gcd m (table.getD (k + 2) 0) ≠ 1 ∨
        Nat.gcd m (table.take (k + 3)).dropLast.prod = 1 := by
  have h := List.all_eq_true.mp checkAll_true k (List.mem_range.mpr hk)
  unfold checkStep at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  refine ⟨h.1.1.1.1, ?_, h.1.1.2, h.1.2, fun m hm => ?_⟩
  · simpa using h.1.1.1.2
  · have hm' := h.2 m hm
    rcases hm' with ((h0 | h1) | h2) | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))


theorem next_eq {k : ℕ} (hk : k < 330)
    (hL : L k = (table.take (k + 3)).reverse) :
    next (L k) = table.getD (k + 3) 0 := by
  obtain ⟨htpos, htmask, htcop, htgcd, hmin⟩ := checkStep_components hk
  set pref := table.take (k + 3) with hpref
  set prev := table.getD (k + 2) 0 with hprev
  set t := table.getD (k + 3) 0 with ht
  have htmem : t ∈ {m : ℕ | 0 < m ∧ m ∉ (prev :: pref.dropLast.reverse) ∧
      Nat.Coprime m prev ∧ ∃ x ∈ pref.dropLast.reverse, ¬ Nat.Coprime m x} := by
    refine ⟨htpos, ?_, htcop, ?_⟩
    · intro hmem
      have hmem' : t ∈ pref := by
        have : t ∈ pref.reverse := by
          rw [reverse_pref hk]
          exact hmem
        exact List.mem_reverse.mp this
      have hbit := testBit_maskOf pref t
      simp [hmem'] at hbit
      exact htmask hbit
    · by_contra hnex
      simp only [not_exists, not_and, not_not] at hnex
      have hcop : Nat.Coprime t pref.dropLast.prod :=
        Nat.coprime_list_prod_right_iff.mpr (fun x hx =>
          hnex x (List.mem_reverse.mpr hx))
      exact htgcd hcop
  have hge : ∀ m ∈ {m : ℕ | 0 < m ∧ m ∉ (prev :: pref.dropLast.reverse) ∧
      Nat.Coprime m prev ∧ ∃ x ∈ pref.dropLast.reverse, ¬ Nat.Coprime m x},
      t ≤ m := by
    rintro m ⟨hmpos, hmmem, hmcop, x, hxmem, hxcop⟩
    by_contra hlt
    have hlt' : m < t := by omega
    rcases hmin m hlt' with h0 | hbit | hgcdprev | hgcdprod
    · omega
    · have hmem' : m ∈ pref := by
        have h := testBit_maskOf pref m
        rw [hbit] at h
        exact of_decide_eq_true h.symm
      apply hmmem
      have : m ∈ pref.reverse := List.mem_reverse.mpr hmem'
      rwa [reverse_pref hk] at this
    · exact hgcdprev hmcop
    · have hcop : Nat.Coprime m pref.dropLast.prod := hgcdprod
      have := Nat.coprime_list_prod_right_iff.mp hcop x
        (List.mem_reverse.mp hxmem)
      exact hxcop this
  rw [hL, reverse_pref hk]
  show sInf {m : ℕ | 0 < m ∧ m ∉ (prev :: pref.dropLast.reverse) ∧
      Nat.Coprime m prev ∧ ∃ x ∈ pref.dropLast.reverse, ¬ Nat.Coprime m x} = t
  exact le_antisymm (Nat.sInf_le htmem) (le_csInf ⟨t, htmem⟩ hge)

theorem L_eq : ∀ k, k ≤ 330 → L k = (table.take (k + 3)).reverse := by
  intro k
  induction k with
  | zero => intro _; decide
  | succ k ih =>
    intro hk
    have hk330 : k < 330 := by omega
    have ih' := ih (by omega)
    have htake : table.take (k + 4) =
        table.take (k + 3) ++ [table.getD (k + 3) 0] := by
      have h1 : k + 4 = (k + 3) + 1 := rfl
      rw [h1, List.take_add_one]
      simp [List.getElem?_eq_getElem
        (show k + 3 < table.length by rw [table_length]; omega) ]
    have h2 : k + 1 + 3 = k + 4 := by omega
    rw [h2, htake]
    show next (L k) :: L k = _
    rw [next_eq hk330 ih', ih']
    simp [List.reverse_append]

theorem length_L (k : ℕ) : (L k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => show (next (L k) :: L k).length = k + 1 + 3; simp [ih]

theorem reverse_take_table : ∀ j, ((L (330 + j)).reverse).take 333 = table := by
  intro j
  induction j with
  | zero =>
    have h := L_eq 330 (le_refl 330)
    simp only [Nat.add_zero] at h ⊢
    have htake : table.take 333 = table :=
      List.take_of_length_le (by rw [table_length])
    simp only [h, List.reverse_reverse, htake]
  | succ j ih =>
    have h1 : 330 + (j + 1) = (330 + j) + 1 := by omega
    rw [h1]
    show ((next (L (330 + j)) :: L (330 + j)).reverse).take 333 = table
    rw [List.reverse_cons, List.take_append_of_le_length]
    · exact ih
    · rw [List.length_reverse, length_L]; omega

theorem a_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 333) :
    a n = table.getD (n - 1) 0 := by
  unfold a
  by_cases hn330 : n ≤ 330
  · rw [L_eq n hn330, List.reverse_reverse]
    simp [List.getD_eq_getElem?_getD, show n - 1 < n + 3 by omega]
  · have hn' : n = 331 ∨ n = 332 ∨ n = 333 := by omega
    rcases hn' with rfl | rfl | rfl
    · have h := reverse_take_table 1
      have h2 : (L 331).reverse.getD 330 0 =
          ((L 331).reverse.take 333).getD 330 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [h2]
      show ((L (330 + 1)).reverse.take 333).getD 330 0 = table.getD 330 0
      rw [h]
    · have h := reverse_take_table 2
      have h2 : (L 332).reverse.getD 331 0 =
          ((L 332).reverse.take 333).getD 331 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [h2]
      show ((L (330 + 2)).reverse.take 333).getD 331 0 = table.getD 331 0
      rw [h]
    · have h := reverse_take_table 3
      have h2 : (L 333).reverse.getD 332 0 =
          ((L 333).reverse.take 333).getD 332 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [h2]
      show ((L (330 + 3)).reverse.take 333).getD 332 0 = table.getD 332 0
      rw [h]

theorem a_zero : a 0 = 1 := rfl

theorem a_eq_pred {i : ℕ} (hi : i ≤ 333) :
    a i = if i = 0 then 1 else table.getD (i - 1) 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp [a_zero]
  · simp [hi0, a_eq_table (by omega) hi]


theorem mem_reported_iff {p : ℕ} : p ∈ reported ↔ p ∈ reportedList := by
  simp [reported, reportedList]

theorem h1 : ∀ p : ℕ, p ≤ 157 →
    (predecessorCondition p ↔ p ∈ reported) := by
  intro p hp157
  have hfinal := List.all_eq_true.mp checkFinal_true p
    (List.mem_range.mpr (by omega : p < 158))
  simp only [Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hfinal
  by_cases hprime : p.Prime
  · have hpb : primeB p = true := primeB_iff.mpr hprime
    rw [hpb] at hfinal
    simp only [Bool.not_true, Bool.false_eq_true, false_or] at hfinal
    obtain ⟨hexdvd, hcondiff⟩ := hfinal
    constructor
    · rintro ⟨hp, h3, n, hn0, hpdvd, hmin, h2, h3pred⟩
      by_cases hn333 : n ≤ 333
      · have hcond : condAt p (n - 1) = true := by
          unfold condAt
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range]
          refine ⟨⟨⟨⟨h3, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · have h := hpdvd
            rw [a_eq_table hn0 hn333] at h
            exact h
          · have h := h2
            have hpredeq : a (n - 1) =
                if n - 1 = 0 then 1 else table.getD (n - 1 - 1) 0 :=
              a_eq_pred (by omega)
            rw [hpredeq] at h
            exact h
          · have h := h3pred
            have hpredeq : a (n - 1) =
                if n - 1 = 0 then 1 else table.getD (n - 1 - 1) 0 :=
              a_eq_pred (by omega)
            rw [hpredeq] at h
            exact h
          · intro j hj
            have h := hmin (j + 1) (by omega) (by omega)
            rw [a_eq_table (by omega : 1 ≤ j + 1) (by omega)] at h
            have hidx : j + 1 - 1 = j := by omega
            rw [hidx] at h
            cases hdec : decide (p ∣ table.getD j 0) <;> simp_all
        have hany : (List.range 333).any (fun i => condAt p i) = true :=
          List.any_eq_true.mpr ⟨n - 1, List.mem_range.mpr (by omega), hcond⟩
        rw [hany] at hcondiff
        have hlist : p ∈ reportedList := of_decide_eq_true hcondiff.symm
        exact mem_reported_iff.mpr hlist
      · exfalso
        obtain ⟨i, hi333, hidvd⟩ := List.any_eq_true.mp hexdvd
        rw [List.mem_range] at hi333
        simp only [decide_eq_true_eq] at hidvd
        have h := hmin (i + 1) (by omega) (by omega)
        apply h
        rw [a_eq_table (by omega : 1 ≤ i + 1) (by omega)]
        have hidx : i + 1 - 1 = i := by omega
        rw [hidx]
        exact hidvd
    · intro hrep
      have hlist : p ∈ reportedList := mem_reported_iff.mp hrep
      have hany : (List.range 333).any (fun i => condAt p i) = true := by
        rw [hcondiff]
        simp [hlist]
      obtain ⟨i, hi333, hcond⟩ := List.any_eq_true.mp hany
      rw [List.mem_range] at hi333
      unfold condAt at hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hcond
      obtain ⟨⟨⟨⟨h3, hpdvd⟩, h2⟩, h3pred⟩, hall⟩ := hcond
      refine ⟨hprime, h3, i + 1, by omega, ?_, ?_, ?_, ?_⟩
      · rw [a_eq_table (by omega : 1 ≤ i + 1) (by omega)]
        have hidx : i + 1 - 1 = i := by omega
        rw [hidx]
        exact hpdvd
      · intro j hj0 hji
        rw [a_eq_table hj0 (by omega)]
        have h := hall (j - 1) (by omega)
        simpa using h
      · have hpredeq : a i =
            if i = 0 then 1 else table.getD (i - 1) 0 :=
          a_eq_pred (by omega)
        have hidx : i + 1 - 1 = i := by omega
        rw [hidx, hpredeq]
        exact h2
      · have hpredeq : a i =
            if i = 0 then 1 else table.getD (i - 1) 0 :=
          a_eq_pred (by omega)
        have hidx : i + 1 - 1 = i := by omega
        rw [hidx, hpredeq]
        exact h3pred
  · constructor
    · rintro ⟨hp, -⟩
      exact absurd hp hprime
    · intro hrep
      exfalso
      have hlist : p ∈ reportedList := mem_reported_iff.mp hrep
      simp only [reportedList, List.mem_cons, List.not_mem_nil, or_false] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> norm_num at hprime


end OeisA372078H1

theorem OMA.solution : OMA.R_oeis_a372078_R1.H1 :=
  OeisA372078H1.h1
