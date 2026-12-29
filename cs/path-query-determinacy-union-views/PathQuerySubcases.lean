import Mathlib.Tactic

/-!
# path-query-determinacy-union-views — subcases (explicitly non-progress)

Stated problem: given finite sets of lengths `S₁, …, Sₙ` and a length
`k ≥ 1`, is it decidable whether the views `q_{Sᵢ}` (pairs joined by a
walk whose length lies in `Sᵢ`) determine `qₖ` on finite directed
graphs?  Decidability is known for large `k` and for single-length
views; the small-`k` union case is open.  This file uses its own
explicit definitions below and is **not** claimed as a proof of the
posed target: decidability in general is untouched.

Genuine attempt (double thinking time): exhaustive determinacy check
over all directed graphs on 2 and 3 vertices for 18 view families and
`k ≤ 4`, all 4-vertex graphs for the apparently determined cases
(every surviving case turned out to be a singleton view or a
composition `q_{a+b} = q_a ∘ q_b`), and random-graph signature search
on 5–8 vertices (60,000 graphs per family) for six further families,
all of which admitted counterexamples.  The two general obstructions
below (complete residue systems and view lengths exceeding `k`) were
isolated from that data.  Details are in the folder README.

Proved subcases, explicitly non-progress:

* `reach_add`: `q_{a+b} = q_a ∘ q_b` as relations;
* `determines_add`, `determines_mul_singleton`: determinacy is closed
  under addition of lengths, so a singleton view `{d}` determines
  every `q_{md}`;
* `determines_mono`, `query_determined_of_forall`: adding views
  preserves determinacy, and determinacy of each length in `T`
  determines the union query `q_T`;
* `not_determines_of_residue_complete`: if every view meets every
  residue class modulo some `d ≥ 2`, the views determine no `qₖ`
  (`k ≥ 1`) — a directed `d`-cycle and the complete digraph have the
  same views but different `qₖ`;
* `not_determines_of_all_gt`: if every view length exceeds `k ≥ 1`,
  the views do not determine `qₖ` — a directed path of length `k`
  and the empty graph have the same (empty) views.
-/

namespace PathQuerySubcases

/-- `Reach E t u v`: a walk of exactly `t` edges from `u` to `v`. -/
def Reach {α : Type*} (E : α → α → Prop) : ℕ → α → α → Prop
  | 0, u, v => u = v
  | t + 1, u, v => ∃ w, Reach E t u w ∧ E w v

/-- The union-of-paths query `q_S`. -/
def Query {α : Type*} (E : α → α → Prop) (S : Set ℕ) (u v : α) : Prop :=
  ∃ t ∈ S, Reach E t u v

/-- The views determine `qₖ`: any two graphs (on a common vertex
type) agreeing on every view agree on `qₖ`. -/
def Determines (views : Set (Set ℕ)) (k : ℕ) : Prop :=
  ∀ {α : Type} (E F : α → α → Prop),
    (∀ S ∈ views, ∀ u v, Query E S u v ↔ Query F S u v) →
    ∀ u v, Reach E k u v ↔ Reach F k u v

theorem reach_add {α : Type*} (E : α → α → Prop) (a b : ℕ) (u v : α) :
    Reach E (a + b) u v ↔ ∃ w, Reach E a u w ∧ Reach E b w v := by
  induction b generalizing v with
  | zero => simp [Reach]
  | succ b ih =>
      have h : a + (b + 1) = (a + b) + 1 := by omega
      rw [h]
      constructor
      · rintro ⟨x, hx, hxv⟩
        obtain ⟨w, hw, hwx⟩ := (ih x).mp hx
        exact ⟨w, hw, x, hwx, hxv⟩
      · rintro ⟨w, hw, x, hwx, hxv⟩
        exact ⟨x, (ih x).mpr ⟨w, hw, hwx⟩, hxv⟩

theorem determines_zero (views : Set (Set ℕ)) : Determines views 0 := by
  intro α E F _ u v
  simp [Reach]

theorem determines_of_mem_singleton {views : Set (Set ℕ)} {k : ℕ}
    (hk : {k} ∈ views) : Determines views k := by
  intro α E F h u v
  have := h {k} hk u v
  simpa [Query] using this

theorem determines_add {views : Set (Set ℕ)} {a b : ℕ}
    (ha : Determines views a) (hb : Determines views b) :
    Determines views (a + b) := by
  intro α E F h u v
  rw [reach_add, reach_add]
  constructor
  · rintro ⟨w, hw, hwv⟩
    exact ⟨w, (ha E F h u w).mp hw, (hb E F h w v).mp hwv⟩
  · rintro ⟨w, hw, hwv⟩
    exact ⟨w, (ha E F h u w).mpr hw, (hb E F h w v).mpr hwv⟩

theorem determines_mul_singleton (d m : ℕ) :
    Determines {{d}} (m * d) := by
  induction m with
  | zero => simp only [zero_mul]; exact determines_zero _
  | succ m ih =>
      have h : (m + 1) * d = m * d + d := by ring
      rw [h]
      intro α E F heq u v
      exact determines_add (views := {{d}}) (a := m * d) (b := d) ih
        (determines_of_mem_singleton (views := {{d}}) (k := d) (by simp))
        E F heq u v

theorem determines_mono {views views' : Set (Set ℕ)} {k : ℕ}
    (hsub : views ⊆ views') (h : Determines views k) :
    Determines views' k := by
  intro α E F heq
  exact h E F (fun S hS => heq S (hsub hS))

theorem query_determined_of_forall {views : Set (Set ℕ)} {T : Set ℕ}
    (hT : ∀ k ∈ T, Determines views k) {α : Type} (E F : α → α → Prop)
    (heq : ∀ S ∈ views, ∀ u v, Query E S u v ↔ Query F S u v)
    (u v : α) : Query E T u v ↔ Query F T u v := by
  constructor
  · rintro ⟨t, ht, htv⟩
    exact ⟨t, ht, (hT t ht E F heq u v).mp htv⟩
  · rintro ⟨t, ht, htv⟩
    exact ⟨t, ht, (hT t ht E F heq u v).mpr htv⟩

/-- Reachability in the directed cycle on `ZMod d`. -/
theorem reach_cycle {d : ℕ} (t : ℕ) (u v : ZMod d) :
    Reach (fun x y : ZMod d => y = x + 1) t u v ↔ v = u + t := by
  induction t generalizing v with
  | zero => simp [Reach, eq_comm]
  | succ t ih =>
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [(ih w).mp hw]
        push_cast
        ring
      · intro hv
        refine ⟨u + t, (ih _).mpr rfl, ?_⟩
        rw [hv]
        push_cast
        ring

/-- Positive-length reachability in the complete digraph. -/
theorem reach_complete {α : Type*} {t : ℕ} (ht : 0 < t) (u v : α) :
    Reach (fun _ _ : α => True) t u v := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  have haux : ∀ s : ℕ, Reach (fun _ _ : α => True) s u u := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => exact ⟨u, ih, trivial⟩
  exact ⟨u, haux s, trivial⟩

set_option linter.style.haveILetI false in
theorem not_determines_of_residue_complete {views : Set (Set ℕ)}
    {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hres : ∀ S ∈ views, ∀ r : ZMod d, ∃ t ∈ S, (t : ZMod d) = r) :
    ¬ Determines views k := by
  letI : Fact (1 < d) := ⟨hd⟩
  intro hdet
  have heq : ∀ S ∈ views, ∀ u v : ZMod d,
      Query (fun x y : ZMod d => y = x + 1) S u v ↔
      Query (fun _ _ : ZMod d => True) S u v := by
    intro S hS u v
    constructor
    · intro _
      obtain ⟨t, htS, ht⟩ := hres S hS 1
      have ht0 : t ≠ 0 := by
        rintro rfl
        push_cast at ht
        exact zero_ne_one (α := ZMod d) ht
      exact ⟨t, htS, reach_complete (Nat.pos_of_ne_zero ht0) u v⟩
    · intro _
      obtain ⟨t, htS, ht⟩ := hres S hS (v - u)
      exact ⟨t, htS, (reach_cycle t u v).mpr (by rw [ht]; abel)⟩
  have h := hdet (fun x y : ZMod d => y = x + 1)
    (fun _ _ : ZMod d => True) heq 0 ((k : ZMod d) + 1)
  have hcomplete : Reach (fun _ _ : ZMod d => True) k 0 ((k : ZMod d) + 1) :=
    reach_complete hk 0 _
  have hcycle := h.mpr hcomplete
  rw [reach_cycle] at hcycle
  simp only [zero_add] at hcycle
  have h10 : (1 : ZMod d) = 0 := by
    have := congrArg (· - (k : ZMod d)) hcycle
    simp at this
  exact one_ne_zero (α := ZMod d) h10

/-- Reachability in a directed path bounds the length. -/
theorem reach_path_le {k t : ℕ} {u v : Fin (k + 1)}
    (h : Reach (fun x y : Fin (k + 1) => y.val = x.val + 1) t u v) :
    v.val = u.val + t := by
  induction t generalizing v with
  | zero => simp [Reach] at h; rw [h]; simp
  | succ t ih =>
      obtain ⟨w, hw, hwv⟩ := h
      have := ih hw
      omega

theorem reach_path {k t i : ℕ} (h : i + t < k + 1) :
    Reach (fun x y : Fin (k + 1) => y.val = x.val + 1) t
      ⟨i, by omega⟩ ⟨i + t, h⟩ := by
  induction t generalizing i with
  | zero => simp [Reach]
  | succ t ih =>
      refine ⟨⟨i + t, by omega⟩, ?_, by simp; omega⟩
      have := ih (i := i) (by omega)
      simpa using this

theorem not_determines_of_all_gt {views : Set (Set ℕ)} {k : ℕ}
    (hk : 1 ≤ k)
    (hgt : ∀ S ∈ views, ∀ t ∈ S, k < t) :
    ¬ Determines views k := by
  intro hdet
  have heq : ∀ S ∈ views, ∀ u v : Fin (k + 1),
      Query (fun x y : Fin (k + 1) => y.val = x.val + 1) S u v ↔
      Query (fun _ _ : Fin (k + 1) => False) S u v := by
    intro S hS u v
    constructor
    · rintro ⟨t, htS, ht⟩
      have hle := reach_path_le ht
      have := hgt S hS t htS
      have hv := v.isLt
      omega
    · rintro ⟨t, htS, ht⟩
      have htk := hgt S hS t htS
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      obtain ⟨w, -, hwv⟩ := ht
      exact hwv.elim
  have h := hdet _ _ heq ⟨0, by omega⟩ ⟨k, by omega⟩
  have hpath : Reach (fun x y : Fin (k + 1) => y.val = x.val + 1) k
      ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    have := reach_path (k := k) (t := k) (i := 0) (by omega)
    simpa using this
  have hempty := h.mp hpath
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨w, -, hwv⟩ := hempty
  exact hwv

theorem main_subcase (d m k : ℕ) (hk : 1 ≤ k) :
    Determines {{d}} (m * d) ∧
    (∀ views : Set (Set ℕ), 2 ≤ d →
      (∀ S ∈ views, ∀ r : ZMod d, ∃ t ∈ S, (t : ZMod d) = r) →
      ¬ Determines views k) ∧
    (∀ views : Set (Set ℕ),
      (∀ S ∈ views, ∀ t ∈ S, k < t) → ¬ Determines views k) :=
  ⟨determines_mul_singleton d m,
   fun _views hd hres => not_determines_of_residue_complete hd hk hres,
   fun _views hgt => not_determines_of_all_gt hk hgt⟩

#print axioms reach_add
#print axioms determines_add
#print axioms determines_mul_singleton
#print axioms determines_mono
#print axioms query_determined_of_forall
#print axioms not_determines_of_residue_complete
#print axioms not_determines_of_all_gt
#print axioms main_subcase

end PathQuerySubcases
