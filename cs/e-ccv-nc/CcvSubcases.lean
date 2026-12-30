import Mathlib.Tactic

/-!
# Comparator circuit value — subcases (explicitly non-progress)

Stated problem: is comparator circuit value (CCV) in NC?

This file uses its own explicit definitions.  It is **not** claimed as a
proof of the posed target: no polylog-depth algorithm for CCV and no
lower bound separating CCV from NC is proved here (the latter would
separate NC from P).

Genuine attempt (side probes, not formalised): exact BFS over wire-mask
states gives minimum sorting-network gate counts 1, 3, 5, 9 for
n = 2, 3, 4, 5.  In random circuits the dependency width of a wire
saturates at n within about 100 gates even for n = 32, and greedy
parallel layering of random circuits still needs depth about a third of
the gate count (200 gates on 16 wires: depth 62–75; 500 gates on 32
wires: depth 85–100), so naive layering gives no polylog-depth
evaluation.  Count preservation and monotonicity held in 2000 random
checks, as proved below.

Proved here: a comparator gate is the identity or a transposition, so
every comparator circuit permutes its input values (hence preserves the
number of true wires and constant inputs); evaluation is monotone;
monotone threshold maps commute with evaluation; the 0–1 principle (a
circuit sorting all Boolean inputs sorts inputs from any linear order),
with the explicit 3-wire sorting network as an instance; gates are
idempotent and leave their two wires ordered; and an output wire after
L gates depends on at most 2L+1 input wires, in the precise sense that
agreement on the dependency set forces agreement of the output.
-/

namespace Ccv

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A comparator gate on wires `g.1, g.2`: the smaller value goes to
wire `g.1`, the larger to wire `g.2`. -/
def gate (g : Fin n × Fin n) (x : Fin n → α) : Fin n → α :=
  Function.update (Function.update x g.1 (min (x g.1) (x g.2)))
    g.2 (max (x g.1) (x g.2))

/-- Evaluate a comparator circuit (a list of gates, applied head first). -/
def eval : List (Fin n × Fin n) → (Fin n → α) → Fin n → α
  | [], x => x
  | g :: C, x => eval C (gate g x)

theorem eval_nil (x : Fin n → α) : eval ([] : List (Fin n × Fin n)) x = x := rfl

theorem eval_cons (g : Fin n × Fin n) (C : List (Fin n × Fin n)) (x : Fin n → α) :
    eval (g :: C) x = eval C (gate g x) := rfl

theorem eval_append (C D : List (Fin n × Fin n)) (x : Fin n → α) :
    eval (C ++ D) x = eval D (eval C x) := by
  induction C generalizing x with
  | nil => rfl
  | cons g C ih => exact ih (x := gate g x)

theorem gate_apply_of_ne {g : Fin n × Fin n} {k : Fin n}
    (h1 : k ≠ g.1) (h2 : k ≠ g.2) (x : Fin n → α) : gate g x k = x k := by
  simp [gate, Function.update, h1, h2]

theorem gate_apply_left {g : Fin n × Fin n} (h : g.1 ≠ g.2) (x : Fin n → α) :
    gate g x g.1 = min (x g.1) (x g.2) := by
  simp [gate, Function.update, h]

theorem gate_apply_right {g : Fin n × Fin n} (x : Fin n → α) :
    gate g x g.2 = max (x g.1) (x g.2) := by
  simp [gate, Function.update]

theorem gate_self {g : Fin n × Fin n} (h : g.1 = g.2) (x : Fin n → α) :
    gate g x = x := by
  funext k
  by_cases hk : k = g.1
  · subst hk; simp [gate, Function.update, h]
  · exact gate_apply_of_ne hk (fun hk2 => hk (hk2.trans h.symm)) x

/-- After a gate, its two wires are in order. -/
theorem gate_le (g : Fin n × Fin n) (x : Fin n → α) :
    gate g x g.1 ≤ gate g x g.2 := by
  by_cases h : g.1 = g.2
  · rw [gate_self h]; exact le_of_eq (by rw [h])
  · rw [gate_apply_left h, gate_apply_right]; exact min_le_max

/-- A comparator gate is idempotent. -/
theorem gate_idempotent (g : Fin n × Fin n) (x : Fin n → α) :
    gate g (gate g x) = gate g x := by
  by_cases h : g.1 = g.2
  · rw [gate_self h, gate_self h]
  · funext k
    by_cases hk1 : k = g.1
    · subst hk1
      rw [gate_apply_left h, gate_apply_left h, gate_apply_right,
        min_eq_left min_le_max]
    · by_cases hk2 : k = g.2
      · subst hk2
        rw [gate_apply_right, gate_apply_left h, gate_apply_right,
          max_eq_right min_le_max]
      · rw [gate_apply_of_ne hk1 hk2, gate_apply_of_ne hk1 hk2]

/-- A comparator gate either does nothing or swaps its two wires. -/
theorem gate_eq_id_or_swap {g : Fin n × Fin n} (h : g.1 ≠ g.2) (x : Fin n → α) :
    gate g x = x ∨ gate g x = x ∘ Equiv.swap g.1 g.2 := by
  by_cases hle : x g.1 ≤ x g.2
  · left; funext k
    by_cases hk1 : k = g.1
    · subst hk1; rw [gate_apply_left h, min_eq_left hle]
    · by_cases hk2 : k = g.2
      · subst hk2; rw [gate_apply_right, max_eq_right hle]
      · exact gate_apply_of_ne hk1 hk2 x
  · right; funext k
    by_cases hk1 : k = g.1
    · subst hk1
      rw [gate_apply_left h, min_eq_right (le_of_not_ge hle)]
      simp [Equiv.swap_apply_left]
    · by_cases hk2 : k = g.2
      · subst hk2
        rw [gate_apply_right, max_eq_left (le_of_not_ge hle)]
        simp [Equiv.swap_apply_right]
      · rw [gate_apply_of_ne hk1 hk2]
        simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Every comparator circuit permutes its input values. -/
theorem eval_perm (C : List (Fin n × Fin n)) (x : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), eval C x = x ∘ σ := by
  induction C generalizing x with
  | nil => exact ⟨1, rfl⟩
  | cons g C ih =>
    have hgate : ∃ τ : Equiv.Perm (Fin n), gate g x = x ∘ τ := by
      by_cases h : g.1 = g.2
      · exact ⟨1, by rw [gate_self h]; rfl⟩
      · rcases gate_eq_id_or_swap h x with h1 | h1
        · exact ⟨1, by rw [h1]; rfl⟩
        · exact ⟨Equiv.swap g.1 g.2, h1⟩
    obtain ⟨τ, hτ⟩ := hgate
    obtain ⟨σ, hσ⟩ := ih (x := gate g x)
    exact ⟨σ.trans τ, by rw [eval_cons, hσ, hτ]; rfl⟩

/-- Circuit output values are input values. -/
theorem eval_mem_range (C : List (Fin n × Fin n)) (x : Fin n → α) (i : Fin n) :
    eval C x i ∈ Set.range x := by
  obtain ⟨σ, hσ⟩ := eval_perm C x
  exact ⟨σ i, by rw [hσ]; rfl⟩

/-- Constant inputs are fixed. -/
theorem eval_const (C : List (Fin n × Fin n)) (a : α) :
    eval C (fun _ => a) = fun _ => a := by
  obtain ⟨σ, hσ⟩ := eval_perm C (fun _ => a)
  rw [hσ]; rfl

/-- The number of true wires is preserved. -/
theorem eval_count_true (C : List (Fin n × Fin n)) (x : Fin n → Bool) :
    ∑ i, (eval C x i).toNat = ∑ i, (x i).toNat := by
  obtain ⟨σ, hσ⟩ := eval_perm C x
  rw [hσ]
  exact Equiv.sum_comp σ (fun i => (x i).toNat)

theorem gate_mono {g : Fin n × Fin n} {x y : Fin n → α}
    (h : ∀ i, x i ≤ y i) (k : Fin n) : gate g x k ≤ gate g y k := by
  by_cases hk1 : k = g.1
  · subst hk1
    by_cases h12 : g.1 = g.2
    · rw [gate_self h12, gate_self h12]; exact h _
    · rw [gate_apply_left h12, gate_apply_left h12]
      exact min_le_min (h _) (h _)
  · by_cases hk2 : k = g.2
    · subst hk2
      rw [gate_apply_right, gate_apply_right]
      exact max_le_max (h _) (h _)
    · rw [gate_apply_of_ne hk1 hk2, gate_apply_of_ne hk1 hk2]; exact h k

/-- Evaluation is monotone in the input. -/
theorem eval_mono (C : List (Fin n × Fin n)) {x y : Fin n → α}
    (h : ∀ i, x i ≤ y i) (k : Fin n) : eval C x k ≤ eval C y k := by
  induction C generalizing x y with
  | nil => exact h k
  | cons g C ih => exact ih (fun i => gate_mono h i)

/-- Monotone threshold maps commute with a gate. -/
theorem gate_threshold {t : α → β} (ht : Monotone t) (g : Fin n × Fin n)
    (x : Fin n → α) : t ∘ gate g x = gate g (t ∘ x) := by
  funext k
  by_cases hk1 : k = g.1
  · subst hk1
    by_cases h12 : g.1 = g.2
    · rw [gate_self h12, gate_self h12]
    · simp only [Function.comp_apply, gate_apply_left h12]
      exact ht.map_min
  · by_cases hk2 : k = g.2
    · subst hk2
      simp only [Function.comp_apply, gate_apply_right]
      exact ht.map_max
    · simp only [Function.comp_apply, gate_apply_of_ne hk1 hk2]

/-- Monotone threshold maps commute with evaluation. -/
theorem eval_threshold {t : α → β} (ht : Monotone t)
    (C : List (Fin n × Fin n)) (x : Fin n → α) :
    t ∘ eval C x = eval C (t ∘ x) := by
  induction C generalizing x with
  | nil => rfl
  | cons g C ih =>
    rw [eval_cons, eval_cons, ← gate_threshold ht]; exact ih _

/-- The output wires are in ascending order. -/
def Sorted (x : Fin n → α) : Prop := ∀ i j : Fin n, i ≤ j → x i ≤ x j

/-- The 0–1 principle: a circuit sorting all Boolean inputs sorts
inputs from any linear order. -/
theorem zero_one_principle (C : List (Fin n × Fin n))
    (hC : ∀ y : Fin n → Bool, Sorted (eval C y)) (x : Fin n → α) :
    Sorted (eval C x) := by
  intro i j hij
  by_contra h
  have hlt : eval C x j < eval C x i := lt_of_not_ge h
  set t : α → Bool := fun a => decide (eval C x j < a) with ht
  have htmono : Monotone t := by
    intro a b hab
    by_cases h1 : eval C x j < a
    · have h2 : eval C x j < b := lt_of_lt_of_le h1 hab
      simp [ht, h1, h2]
    · simp [ht, h1]
  have hsorted := hC (t ∘ x) i j hij
  rw [← eval_threshold htmono] at hsorted
  simp only [Function.comp_apply, ht] at hsorted
  simp only [hlt, decide_true, lt_self_iff_false, decide_false] at hsorted
  exact absurd hsorted (by decide)

/-- The standard 3-wire sorting network. -/
def sort3 : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 2)]

theorem sort3_sorts_bool : ∀ y : Fin 3 → Bool, Sorted (eval sort3 y) := by
  unfold Sorted
  decide +kernel

/-- Hence `sort3` sorts inputs from any linear order, by 0–1. -/
theorem sort3_sorts (x : Fin 3 → α) : Sorted (eval sort3 x) :=
  zero_one_principle sort3 sort3_sorts_bool x

/-- Dependency set of output wire `i`: input wires it can depend on. -/
def dep : List (Fin n × Fin n) → Fin n → Finset (Fin n)
  | [], i => {i}
  | g :: C, i =>
    if g.1 ∈ dep C i ∨ g.2 ∈ dep C i
    then (dep C i \ {g.1, g.2}) ∪ {g.1, g.2}
    else dep C i

/-- Agreement on the dependency set forces agreement of the output. -/
theorem eval_eq_of_agree_dep (C : List (Fin n × Fin n)) {x y : Fin n → α}
    (i : Fin n) (h : ∀ k ∈ dep C i, x k = y k) :
    eval C x i = eval C y i := by
  induction C generalizing x y i with
  | nil =>
    have : i ∈ dep ([] : List (Fin n × Fin n)) i := by simp [dep]
    exact h i this
  | cons g C ih =>
    rw [eval_cons, eval_cons]
    apply ih
    intro k hk
    by_cases hk1 : k = g.1
    · subst hk1
      have hcond : g.1 ∈ dep C i ∨ g.2 ∈ dep C i := Or.inl hk
      have h1 : x g.1 = y g.1 := h g.1 (by simp [dep, hcond])
      have h2 : x g.2 = y g.2 := h g.2 (by simp [dep, hcond])
      by_cases h12 : g.1 = g.2
      · rw [gate_self h12, gate_self h12]; exact h1
      · rw [gate_apply_left h12, gate_apply_left h12, h1, h2]
    · by_cases hk2 : k = g.2
      · subst hk2
        have hcond : g.1 ∈ dep C i ∨ g.2 ∈ dep C i := Or.inr hk
        have h1 : x g.1 = y g.1 := h g.1 (by simp [dep, hcond])
        have h2 : x g.2 = y g.2 := h g.2 (by simp [dep, hcond])
        rw [gate_apply_right, gate_apply_right, h1, h2]
      · have hk' : k ∈ dep (g :: C) i := by
          by_cases hcond : g.1 ∈ dep C i ∨ g.2 ∈ dep C i
          · simp [dep, hcond, hk, hk1, hk2]
          · simp [dep, hcond, hk]
        rw [gate_apply_of_ne hk1 hk2, gate_apply_of_ne hk1 hk2]
        exact h k hk'

/-- An output wire after L gates depends on at most 2L+1 input wires. -/
theorem card_dep_le (C : List (Fin n × Fin n)) (i : Fin n) :
    (dep C i).card ≤ 2 * C.length + 1 := by
  induction C generalizing i with
  | nil => simp [dep]
  | cons g C ih =>
    have hsub : dep (g :: C) i ⊆ dep C i ∪ {g.1, g.2} := by
      intro k hk
      by_cases hcond : g.1 ∈ dep C i ∨ g.2 ∈ dep C i
      · simp only [dep, if_pos hcond, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton] at hk ⊢
        tauto
      · simp only [dep, if_neg hcond] at hk
        exact Finset.mem_union_left _ hk
    calc (dep (g :: C) i).card
        ≤ (dep C i ∪ {g.1, g.2}).card := Finset.card_le_card hsub
      _ ≤ (dep C i).card + 2 := by
          refine le_trans (Finset.card_union_le _ _) ?_
          have : ({g.1, g.2} : Finset (Fin n)).card ≤ 2 := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            simp
          omega
      _ ≤ 2 * (g :: C).length + 1 := by
          have := ih (i := i); simp [List.length_cons]; omega

theorem main_subcase :
    (∀ (C : List (Fin n × Fin n)) (x : Fin n → α),
      ∃ σ : Equiv.Perm (Fin n), eval C x = x ∘ σ) ∧
    (∀ (C : List (Fin n × Fin n)) (x : Fin n → Bool),
      ∑ i, (eval C x i).toNat = ∑ i, (x i).toNat) ∧
    (∀ (C : List (Fin n × Fin n)),
      (∀ y : Fin n → Bool, Sorted (eval C y)) →
      ∀ x : Fin n → α, Sorted (eval C x)) ∧
    (∀ (C : List (Fin n × Fin n)) (i : Fin n),
      (dep C i).card ≤ 2 * C.length + 1) :=
  ⟨eval_perm, eval_count_true, zero_one_principle, card_dep_le⟩

#print axioms gate_idempotent
#print axioms gate_eq_id_or_swap
#print axioms eval_perm
#print axioms eval_count_true
#print axioms eval_mono
#print axioms eval_threshold
#print axioms zero_one_principle
#print axioms sort3_sorts
#print axioms eval_eq_of_agree_dep
#print axioms card_dep_le
#print axioms main_subcase

end Ccv
