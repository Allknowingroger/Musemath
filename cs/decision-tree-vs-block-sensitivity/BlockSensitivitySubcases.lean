import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# decision-tree-vs-block-sensitivity — non-progress subcases (entry 540)

Own explicit definitions.  Whether deterministic query complexity
is at most quadratic in block sensitivity is untouched; no such
bound and no separation is proved here.

Proved: flipping a coordinate or a block of coordinates is an
involution changing exactly those coordinates; a singleton block
is sensitive exactly when its coordinate is; the empty block is
never sensitive; pairwise disjoint nonempty blocks number at most
`n` (the `bs ≤ n` shadow); a certificate (a set of coordinates
whose values determine the output) can be enlarged, the full set
always certifies, every sensitive coordinate lies in every
certificate (so sensitivity is at most certificate size), and
every sensitive block meets every certificate, so a family of
pairwise disjoint sensitive blocks numbers at most the size of
any certificate (the `bs ≤ C` shadow); AND is sensitive in every
coordinate at the all-true input, OR at the all-false input, and
parity in every coordinate at every input; quadratic-versus-cubic
arithmetic.
-/

namespace BlockSensitivitySubcases

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {x y : Fin n → Bool}

/-- Flip the coordinates in a block. -/
def flipBlock (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- Coordinate `i` is sensitive at `x`. -/
def Sensitive (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (i : Fin n) : Prop :=
  f (flipBlock x {i}) ≠ f x

/-- Block `B` is sensitive at `x`. -/
def BlockSensitive (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : Finset (Fin n)) : Prop :=
  f (flipBlock x B) ≠ f x

/-- `S` certifies the value of `f` at `x`: agreement on `S`
forces the same output. -/
def Certifies (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (S : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = f x

theorem flipBlock_apply_mem {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    flipBlock x B i = !(x i) := by
  simp [flipBlock, hi]

theorem flipBlock_apply_not_mem {B : Finset (Fin n)} {i : Fin n} (hi : i ∉ B) :
    flipBlock x B i = x i := by
  simp [flipBlock, hi]

theorem flipBlock_flipBlock (B : Finset (Fin n)) :
    flipBlock (flipBlock x B) B = x := by
  funext i
  by_cases hi : i ∈ B <;> simp [flipBlock, hi]

theorem flipBlock_empty : flipBlock x ∅ = x := by
  funext i
  simp [flipBlock]

theorem not_blockSensitive_empty : ¬ BlockSensitive f x ∅ := by
  simp [BlockSensitive, flipBlock_empty]

theorem blockSensitive_singleton_iff {i : Fin n} :
    BlockSensitive f x {i} ↔ Sensitive f x i :=
  Iff.rfl

/-- Pairwise disjoint nonempty blocks in an `n`-element set number
at most `n`: the `bs ≤ n` shadow. -/
theorem card_family_le {ℱ : Finset (Finset (Fin n))}
    (hdisj : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hne : ∀ B ∈ ℱ, B.Nonempty) :
    ℱ.card ≤ n := by
  have hsum : ∑ B ∈ ℱ, B.card ≤ n := by
    have h := Finset.card_le_card (s := ℱ.biUnion id) (t := Finset.univ)
      (Finset.subset_univ _)
    rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fin] at h
    simpa using h
  calc ℱ.card = ∑ _B ∈ ℱ, 1 := by simp
    _ ≤ ∑ B ∈ ℱ, B.card :=
        Finset.sum_le_sum fun B hB => (hne B hB).card_pos
    _ ≤ n := hsum

theorem certifies_univ : Certifies f x Finset.univ := by
  intro y hy
  congr 1
  funext i
  exact hy i (Finset.mem_univ i)

theorem certifies_mono {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hS : Certifies f x S) : Certifies f x T :=
  fun y hy => hS y fun i hi => hy i (hST hi)

/-- Every sensitive coordinate lies in every certificate. -/
theorem mem_of_sensitive {S : Finset (Fin n)} {i : Fin n}
    (hS : Certifies f x S) (hi : Sensitive f x i) : i ∈ S := by
  by_contra hiS
  exact hi (hS _ fun j hj => by
    by_cases hji : j = i
    · subst hji; exact absurd hj hiS
    · simp [flipBlock, Finset.mem_singleton, hji])

/-- Sensitivity at `x` is at most the size of any certificate
at `x`: the `s ≤ C` shadow. -/
theorem card_sensitive_le {S : Finset (Fin n)} (hS : Certifies f x S) :
    (Finset.univ.filter (fun i => f (flipBlock x {i}) ≠ f x)).card ≤ S.card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact mem_of_sensitive hS hi

/-- Every sensitive block meets every certificate. -/
theorem exists_mem_inter_of_blockSensitive {S B : Finset (Fin n)}
    (hS : Certifies f x S) (hB : BlockSensitive f x B) :
    ∃ i, i ∈ B ∧ i ∈ S := by
  by_contra h
  push Not at h
  exact hB (hS _ fun j hj => flipBlock_apply_not_mem (fun hjB => h j hjB hj))

/-- A family of pairwise disjoint sensitive blocks numbers at
most the size of any certificate: the `bs ≤ C` shadow. -/
theorem card_family_le_card_cert {ℱ : Finset (Finset (Fin n))}
    {S : Finset (Fin n)}
    (hdisj : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hsens : ∀ B ∈ ℱ, BlockSensitive f x B)
    (hS : Certifies f x S) :
    ℱ.card ≤ S.card := by
  classical
  choose g hgB hgS using fun B (hB : B ∈ ℱ) =>
    exists_mem_inter_of_blockSensitive hS (hsens B hB)
  have hcard : ℱ.attach.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun B : ℱ => g B.1 B.2)
    · intro B _
      exact Finset.mem_coe.mpr (hgS B.1 B.2)
    · intro B _ C _ hEq
      by_contra hBC
      have hBC' : B.1 ≠ C.1 := fun h => hBC (Subtype.ext h)
      have hdis := hdisj B.2 C.2 hBC'
      simp only [Function.onFun, id] at hdis
      rw [Finset.disjoint_left] at hdis
      have hEq' : g B.1 B.2 = g C.1 C.2 := hEq
      exact hdis (hgB B.1 B.2) (hEq' ▸ hgB C.1 C.2)
  rwa [Finset.card_attach] at hcard

/-- AND of all coordinates. -/
def andFn (x : Fin n → Bool) : Bool := decide (∀ i, x i = true)

/-- OR of all coordinates. -/
def orFn (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)

theorem andFn_sensitive_all_true (i : Fin n) :
    Sensitive andFn (fun _ => true) i := by
  have h1 : andFn (flipBlock (fun _ => true) {i}) = false := by
    simp [andFn, flipBlock]
  have h2 : andFn (fun _ => true : Fin n → Bool) = true := by
    simp [andFn]
  simp [Sensitive, h1, h2]

theorem orFn_sensitive_all_false (i : Fin n) :
    Sensitive orFn (fun _ => false) i := by
  have h1 : orFn (flipBlock (fun _ => false) {i}) = true := by
    simp only [orFn, decide_eq_true_eq]
    exact ⟨i, by simp [flipBlock]⟩
  have h2 : orFn (fun _ => false : Fin n → Bool) = false := by
    simp [orFn]
  simp [Sensitive, h1, h2]

/-- Parity of all coordinates, as a sum in `ZMod 2`. -/
def parityFn (x : Fin n → Bool) : Bool :=
  decide ((∑ i, if x i then (1 : ZMod 2) else 0) = 1)

theorem parityFn_sensitive (x : Fin n → Bool) (i : Fin n) :
    Sensitive parityFn x i := by
  have hsum : (∑ j, if flipBlock x {i} j then (1 : ZMod 2) else 0) =
      (∑ j, if x j then (1 : ZMod 2) else 0) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => if flipBlock x {i} j then (1 : ZMod 2) else 0) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
      (fun j => if x j then (1 : ZMod 2) else 0) (Finset.mem_univ i)]
    have herase : (∑ j ∈ Finset.univ.erase i,
        if flipBlock x {i} j then (1 : ZMod 2) else 0) =
        ∑ j ∈ Finset.univ.erase i, if x j then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_erase] at hj
      simp [flipBlock, Finset.mem_singleton, hj.1]
    rw [herase]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    cases hx : x i
    · simp only [flipBlock, Finset.mem_singleton_self, ↓reduceIte, hx,
        Bool.not_false, Bool.false_eq_true, zero_add]
      rw [add_comm]
    · simp only [flipBlock, Finset.mem_singleton_self, ↓reduceIte, hx,
        Bool.not_true, Bool.false_eq_true, zero_add]
      rw [add_right_comm, h11, zero_add]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (∑ j, if x j then (1 : ZMod 2) else 0) with hS | hS <;>
    simp [Sensitive, parityFn, hsum, hS]

theorem quadratic_le_cubic {b : ℕ} (hb : 1 ≤ b) : b ^ 2 ≤ b ^ 3 := by
  calc b ^ 2 = b ^ 2 * 1 := (mul_one _).symm
    _ ≤ b ^ 2 * b := Nat.mul_le_mul_left _ hb
    _ = b ^ 3 := (pow_succ b 2).symm

theorem cubic_window {b : ℕ} (hb : 2 ≤ b) : b ^ 2 < b ^ 3 := by
  have hpos : 0 < b ^ 2 := pow_pos (by omega) 2
  calc b ^ 2 = b ^ 2 * 1 := (mul_one _).symm
    _ < b ^ 2 * b := (Nat.mul_lt_mul_left hpos).mpr (by omega)
    _ = b ^ 3 := (pow_succ b 2).symm

theorem main_subcase :
    (∀ (f : (Fin n → Bool) → Bool) (x : Fin n → Bool), ¬ BlockSensitive f x ∅) ∧
    (∀ (f : (Fin n → Bool) → Bool) (x : Fin n → Bool),
      Certifies f x Finset.univ) ∧
    (∀ i : Fin n, Sensitive parityFn (fun _ => false) i) :=
  ⟨fun _ _ => not_blockSensitive_empty, fun _ _ => certifies_univ,
    fun i => parityFn_sensitive _ i⟩

#print axioms flipBlock_flipBlock
#print axioms not_blockSensitive_empty
#print axioms card_family_le
#print axioms certifies_univ
#print axioms mem_of_sensitive
#print axioms card_sensitive_le
#print axioms exists_mem_inter_of_blockSensitive
#print axioms card_family_le_card_cert
#print axioms andFn_sensitive_all_true
#print axioms orFn_sensitive_all_false
#print axioms parityFn_sensitive
#print axioms quadratic_le_cubic
#print axioms main_subcase

end BlockSensitivitySubcases
