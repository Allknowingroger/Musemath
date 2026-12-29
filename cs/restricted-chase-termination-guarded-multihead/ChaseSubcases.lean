import Mathlib.Tactic

/-!
# Restricted chase termination for guarded multi-head rules — subcases

Own explicit definitions.  Explicitly non-progress: whether
all-instances restricted chase termination is decidable for
guarded (multi-head) existential rules is untouched.  We model
a rule by its body and (multi-atom) head as finsets of binary
atoms over a trigger `(x, y)` and an existential witness `z`,
restricted applicability as "body present, head not already
satisfied", and prove: satisfaction is monotone in the
instance; a satisfied trigger is never (re-)applicable, in
particular after its own chase step; chase steps only add
facts; a strictly increasing chase inside a bounded instance
cannot be infinite (so bounded-domain chase terminates); a
guarded trigger is determined by its guard fact, so a finite
instance has finitely many guarded triggers; and the classic
chain rule `R(x,y) → ∃z, R(y,z)` has a restricted-applicable
trigger at every finite stage of its chain instance.
-/

namespace Chase

open Finset

/-- A binary atom over natural-number domain elements. -/
abbrev Atom := ℕ × ℕ

/-- An existential rule with frontier trigger `(x, y)` and
existential witness `z`; body and head are finsets of atoms
(multi-head allowed). -/
structure Rule where
  body : ℕ → ℕ → Finset Atom
  head : ℕ → ℕ → ℕ → Finset Atom

/-- The head of `r` at trigger `(x, y)` is already satisfied
in instance `F` by some witness. -/
def Satisfied (r : Rule) (F : Finset Atom) (x y : ℕ) : Prop :=
  ∃ z, r.head x y z ⊆ F

/-- Restricted applicability: body present, head unsatisfied. -/
def Applicable (r : Rule) (F : Finset Atom) (x y : ℕ) : Prop :=
  r.body x y ⊆ F ∧ ¬ Satisfied r F x y

/-- One restricted chase step: add the head atoms for a fresh
(or any) witness at an applicable trigger. -/
def Step (r : Rule) (F G : Finset Atom) : Prop :=
  ∃ x y z, Applicable r F x y ∧ G = F ∪ r.head x y z

theorem satisfied_mono {r : Rule} {F G : Finset Atom}
    (hFG : F ⊆ G) {x y : ℕ} (h : Satisfied r F x y) :
    Satisfied r G x y := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz.trans hFG⟩

theorem not_applicable_of_satisfied {r : Rule} {F : Finset Atom}
    {x y : ℕ} (h : Satisfied r F x y) :
    ¬ Applicable r F x y :=
  fun happ => happ.2 h

theorem step_mono {r : Rule} {F G : Finset Atom}
    (h : Step r F G) : F ⊆ G := by
  obtain ⟨x, y, z, -, rfl⟩ := h
  exact Finset.subset_union_left

theorem not_applicable_after_step {r : Rule} {F G : Finset Atom}
    {x y z : ℕ} (_happ : Applicable r F x y)
    (hG : G = F ∪ r.head x y z) :
    ¬ Applicable r G x y := by
  apply not_applicable_of_satisfied
  refine ⟨z, ?_⟩
  rw [hG]
  exact Finset.subset_union_right

/-- A strictly increasing sequence of finsets with bounded
cardinality cannot exist: bounded chase terminates. -/
theorem no_infinite_bounded {F : ℕ → Finset Atom} {B : ℕ}
    (hstrict : ∀ n, F n ⊂ F (n + 1))
    (hbound : ∀ n, (F n).card ≤ B) : False := by
  have hcard : ∀ n, (F 0).card + n ≤ (F n).card := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hlt : (F k).card < (F (k + 1)).card :=
        Finset.card_lt_card (hstrict k)
      omega
  have := hcard (B + 1)
  have := hbound (B + 1)
  omega

/-- If every instance in a strictly increasing chase stays
inside a fixed finite set of atoms, contradiction; in
particular chase over a bounded domain terminates. -/
theorem no_infinite_inside {F : ℕ → Finset Atom} {U : Finset Atom}
    (hstrict : ∀ n, F n ⊂ F (n + 1))
    (hinside : ∀ n, F n ⊆ U) : False :=
  no_infinite_bounded hstrict
    (fun n => Finset.card_le_card (hinside n))

/-- Guarded triggers of a finite instance are finite: if the
guard atom `(x, y)` itself must lie in `F`, the set of
triggers is contained in `F`. -/
theorem guarded_triggers_finite {F : Finset Atom}
    {P : ℕ → ℕ → Prop}
    (hguard : ∀ x y, P x y → (x, y) ∈ F) :
    {p : ℕ × ℕ | P p.1 p.2}.Finite := by
  apply Set.Finite.subset (Finset.finite_toSet F)
  intro p hp
  exact hguard p.1 p.2 hp

/-- The chain rule `R(x,y) → ∃z, R(y,z)`. -/
def chainRule : Rule where
  body x y := {(x, y)}
  head _x y z := {(y, z)}

/-- The chain instance `{(0,1), (1,2), …, (n-1,n)}`. -/
def chainInstance (n : ℕ) : Finset Atom :=
  (Finset.range n).image (fun i => (i, i + 1))

theorem chain_applicable {n : ℕ} (hn : 1 ≤ n) :
    Applicable chainRule (chainInstance n) (n - 1) n := by
  constructor
  · intro a ha
    simp only [chainRule, Finset.mem_singleton] at ha
    rw [ha]
    simp only [chainInstance, Finset.mem_image, Finset.mem_range]
    exact ⟨n - 1, by omega, by simp [Nat.sub_add_cancel hn]⟩
  · rintro ⟨z, hz⟩
    have hmem : (n, z) ∈ chainInstance n :=
      hz (by simp [chainRule])
    simp only [chainInstance, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨i, hi, hpair⟩ := hmem
    have : i = n := congrArg Prod.fst hpair
    omega

theorem chain_strict (n : ℕ) :
    chainInstance n ⊂ chainInstance (n + 1) := by
  constructor
  · intro a ha
    simp only [chainInstance, Finset.mem_image, Finset.mem_range] at ha ⊢
    obtain ⟨i, hi, rfl⟩ := ha
    exact ⟨i, by omega, rfl⟩
  · intro hsub
    have hmem : (n, n + 1) ∈ chainInstance (n + 1) := by
      simp only [chainInstance, Finset.mem_image, Finset.mem_range]
      exact ⟨n, by omega, rfl⟩
    have := hsub hmem
    simp only [chainInstance, Finset.mem_image, Finset.mem_range] at this
    obtain ⟨i, hi, hpair⟩ := this
    have : i = n := congrArg Prod.fst hpair
    omega

theorem main_subcase :
    (∀ (r : Rule) (F G : Finset Atom), Step r F G → F ⊆ G) ∧
    (∀ (F : ℕ → Finset Atom) (U : Finset Atom),
      (∀ n, F n ⊂ F (n + 1)) → (∀ n, F n ⊆ U) → False) ∧
    (∀ n, 1 ≤ n →
      Applicable chainRule (chainInstance n) (n - 1) n) :=
  ⟨fun _ _ _ h => step_mono h,
   fun _ _ hs hi => no_infinite_inside hs hi,
   fun _ hn => chain_applicable hn⟩

#print axioms satisfied_mono
#print axioms not_applicable_of_satisfied
#print axioms step_mono
#print axioms not_applicable_after_step
#print axioms no_infinite_bounded
#print axioms no_infinite_inside
#print axioms guarded_triggers_finite
#print axioms chain_applicable
#print axioms chain_strict
#print axioms main_subcase

end Chase
