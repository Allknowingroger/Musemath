import Mathlib.Tactic

/-!
# Nonlinear versus linear binary codes — subcases (explicitly non-progress)

Stated problem: for `δ ∈ (0, 1/2)`, let `R₂(δ)` and `R₂ˡⁱⁿ(δ)` be the
limsup optimal asymptotic rates of binary codes, respectively linear binary
codes, at relative distance `δ`.  Does some fixed `δ` have
`R₂(δ) > R₂ˡⁱⁿ(δ)`?

This file uses its own explicit definitions.  It is **not** claimed as a proof
of the posed target: no asymptotic rate separation and no equality of the two
rate functions is proved here.

Genuine attempt (side probes, not formalised): exact constant-weight
optimisation gave `A(9,4,4) = 18`, hence the explicit length-9 distance-4
code of size 20 below; exhaustive systematic-generator search found no linear
`[9,5,4]` or `[10,6,4]` code.  Random greedy codes reached sizes
18, 27, 50, 82 at `(n,d) = (9,4), (10,4), (11,4), (12,4)` and 69 at
`(16,6)`; fixed-size annealing at `(15,5,256)` and `(16,6,256)` stayed far
from feasible.  A first MILP exact-`A₂` run timed out at `(8,3)` with
incumbent 20 and dual bound 24, and was replaced by the constant-weight
formulation above.

Proved here: Hamming distance basics and triangle inequality; the Hamming
(sphere-packing) bound for distance at least 3; a Singleton bound in
coordinate-subset form; a linear code is a code of power-of-two size; every
linear length-9 distance-4 code has at most 16 words (puncture, then Hamming
bound, then power of two); and an explicit nonlinear length-9 distance-4
code with 20 words, a finite separation that does not settle the asymptotic
question.
-/

namespace NonlinearCodes

abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Hamming distance. -/
def dist {n : ℕ} (x y : Word n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- A code with minimum distance at least `d`. -/
def IsCode {n : ℕ} (d : ℕ) (C : Finset (Word n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ dist x y

/-- A linear code with minimum distance at least `d`. -/
def IsLinearCode {n : ℕ} (d : ℕ)
    (C : Submodule (ZMod 2) (Word n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ dist x y

theorem dist_self {n : ℕ} (x : Word n) : dist x x = 0 := by
  simp [dist]

theorem dist_comm {n : ℕ} (x y : Word n) : dist x y = dist y x := by
  unfold dist
  congr 1
  ext i
  simp [ne_comm]

theorem dist_eq_zero_iff {n : ℕ} {x y : Word n} :
    dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
      simp [hi]
    have := Finset.card_pos.mpr ⟨i, this⟩
    unfold dist at h
    omega
  · rintro rfl
    exact dist_self x

theorem dist_triangle {n : ℕ} (x y z : Word n) :
    dist x z ≤ dist x y + dist y z := by
  unfold dist
  have hsub : Finset.univ.filter (fun i => x i ≠ z i) ⊆
      (Finset.univ.filter (fun i => x i ≠ y i)) ∪
        (Finset.univ.filter (fun i => y i ≠ z i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hi ⊢
    by_cases h : x i = y i
    · right
      intro hyz
      exact hi (h.trans hyz)
    · left
      exact h
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Flip one coordinate. -/
def flip {n : ℕ} (x : Word n) (i : Fin n) : Word n :=
  Function.update x i (x i + 1)

theorem flip_ne {n : ℕ} (x : Word n) (i : Fin n) : flip x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp [flip] at hi

theorem dist_flip_le_one {n : ℕ} (x : Word n) (i : Fin n) :
    dist x (flip x i) ≤ 1 := by
  unfold dist flip
  have hsub : Finset.univ.filter
        (fun j => x j ≠ Function.update x i (x i + 1) j) ⊆ {i} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hj ⊢
    by_contra hji
    apply hj
    rw [Function.update_of_ne hji]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i)

/-- Hamming (sphere-packing) bound for minimum distance at least 3. -/
theorem hamming_bound {n : ℕ} {C : Finset (Word n)}
    (hC : IsCode 3 C) : C.card * (n + 1) ≤ 2 ^ n := by
  classical
  let F : C × Option (Fin n) → Word n := fun p =>
    match p.2 with
    | none => p.1.1
    | some i => flip p.1.1 i
  have hFdist : ∀ p : C × Option (Fin n), dist p.1.1 (F p) ≤ 1 := by
    rintro ⟨x, _ | i⟩
    · simp [F, dist_self]
    · exact dist_flip_le_one x i
  have hinj : Function.Injective F := by
    rintro ⟨x, ox⟩ ⟨y, oy⟩ h
    have hxy : x.1 = y.1 := by
      by_contra hne
      have h3 := hC x.1 x.2 y.1 y.2 hne
      have htri := dist_triangle x.1 (F (x, ox)) y.1
      have h1 := hFdist (x, ox)
      have h2 := hFdist (y, oy)
      have h1' : dist (F (x, ox)) y.1 ≤ 1 := by
        rw [h, dist_comm]
        exact h2
      dsimp only at h1
      have hle2 : dist x.1 y.1 ≤ 2 :=
        htri.trans (Nat.add_le_add h1 h1')
      omega
    have hsub : x = y := Subtype.ext hxy
    subst hsub
    cases ox with
    | none =>
      cases oy with
      | none => rfl
      | some j =>
        exfalso
        exact flip_ne x.1 j h.symm
    | some i =>
      cases oy with
      | none =>
        exfalso
        exact flip_ne x.1 i h
      | some j =>
        by_cases hij : i = j
        · subst hij; rfl
        · exfalso
          have hi := congrFun h i
          simp [F, flip, Function.update_of_ne hij] at hi
  have hcard := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_coe] at hcard
  simpa [mul_comm] using hcard

/-- Singleton bound, coordinate-subset form: if `S.card + d = n + 1`, a
distance-`d` code has at most `2 ^ S.card` words. -/
theorem singleton_bound {n d : ℕ} {C : Finset (Word n)}
    (hC : IsCode d C) (S : Finset (Fin n))
    (hS : S.card + d = n + 1) : C.card ≤ 2 ^ S.card := by
  classical
  let F : C → (S → ZMod 2) := fun x i => x.1 i.1
  have hinj : Function.Injective F := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    by_contra hne
    have hd := hC x hx y hy hne
    have hsub : Finset.univ.filter (fun i => x i ≠ y i) ⊆ Sᶜ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl] at hi ⊢
      intro hiS
      apply hi
      have := congrFun h ⟨i, hiS⟩
      simpa [F] using this
    have hle := Finset.card_le_card hsub
    have hcompl : Sᶜ.card = n - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    unfold dist at hd
    rw [hcompl] at hle
    have hdle : d ≤ n - S.card := hd.trans hle
    have hScard : S.card ≤ n := by
      have := Finset.card_le_univ S
      simpa using this
    omega
  have hcard := Fintype.card_le_of_injective F hinj
  simpa using hcard

/-- A linear code has power-of-two size. -/
theorem card_linearCode_eq_pow {n : ℕ}
    (C : Submodule (ZMod 2) (Word n)) :
    Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
  simpa using h

/-- Distance after puncturing the last coordinate drops by at most one. -/
theorem dist_le_dist_puncture_add_one {n : ℕ}
    (x y : Word (n + 1)) :
    dist x y ≤ dist (fun i : Fin n => x i.castSucc)
      (fun i : Fin n => y i.castSucc) + 1 := by
  unfold dist
  have hsub : Finset.univ.filter (fun i => x i ≠ y i) ⊆
      insert (Fin.last n)
        ((Finset.univ.filter
          (fun i : Fin n => x i.castSucc ≠ y i.castSucc)).image
            Fin.castSucc) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image] at hi ⊢
    by_cases hilast : i = Fin.last n
    · left; exact hilast
    · right
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
      exact ⟨j, by simpa using hi, rfl⟩
  calc (Finset.univ.filter (fun i => x i ≠ y i)).card
      ≤ (insert (Fin.last n)
          ((Finset.univ.filter
            (fun i : Fin n => x i.castSucc ≠ y i.castSucc)).image
              Fin.castSucc)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter
            (fun i : Fin n => x i.castSucc ≠ y i.castSucc)).image
              Fin.castSucc).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ.filter
            (fun i : Fin n => x i.castSucc ≠ y i.castSucc)).card + 1 := by
        exact Nat.add_le_add_right Finset.card_image_le 1

/-- Every linear length-9 distance-4 code has at most 16 words. -/
theorem linearCode_nine_four_card_le {C : Submodule (ZMod 2) (Word 9)}
    (hC : IsLinearCode 4 C) : Nat.card C ≤ 16 := by
  classical
  let P : Word 9 → Word 8 := fun x i => x i.castSucc
  let D : Finset (Word 8) :=
    (@Set.toFinset (Word 9) (C : Set (Word 9))
      (Fintype.ofFinite _)).image P
  have hinjOn : Set.InjOn P C := by
    intro x hx y hy hxy
    by_contra hne
    have hd := hC x hx y hy hne
    have hle := dist_le_dist_puncture_add_one x y
    have hP : dist (P x) (P y) = 0 := by
      rw [hxy]; exact dist_self _
    have hP' : dist (fun i : Fin 8 => x i.castSucc)
        (fun i : Fin 8 => y i.castSucc) = 0 := hP
    omega
  have hDcard : D.card = Nat.card C := by
    unfold D
    rw [Finset.card_image_of_injOn]
    · rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      exact @Fintype.card_congr _ _ (Fintype.ofFinite _) _ (Equiv.refl _)
    · intro x hx y hy hxy
      exact hinjOn (by simpa using hx) (by simpa using hy) hxy
  have hDcode : IsCode 3 D := by
    intro u hu v hv hne
    simp only [D] at hu hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x ≠ y := by
      intro h; apply hne; rw [h]
    have hd := hC x (by simpa using hx) y (by simpa using hy) hxy
    have hle := dist_le_dist_puncture_add_one x y
    show 3 ≤ dist (fun i : Fin 8 => x i.castSucc)
      (fun i : Fin 8 => y i.castSucc)
    omega
  have hham := hamming_bound hDcode
  rw [hDcard] at hham
  have hpow := card_linearCode_eq_pow C
  by_contra hgt
  have hgt : 17 ≤ Nat.card C := Nat.lt_of_not_ge hgt
  have hrank : 5 ≤ Module.finrank (ZMod 2) C := by
    by_contra hr
    have hr : Module.finrank (ZMod 2) C < 5 := Nat.lt_of_not_ge hr
    interval_cases h : Module.finrank (ZMod 2) C <;> omega
  have : 32 ≤ Nat.card C := by
    rw [hpow]
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ Module.finrank (ZMod 2) C :=
          Nat.pow_le_pow_right (by norm_num) hrank
  omega

/-- Word whose `i`-th coordinate is the `i`-th binary digit of `k`. -/
def wordOfNat {n : ℕ} (k : ℕ) : Word n :=
  fun i => ((k >>> i.val) % 2 : ℕ)

/-- The explicit 20-word length-9 distance-4 code, as binary numbers
(bit `i` is coordinate `i`). -/
def explicitCode : Finset (Word 9) :=
  ([0, 464, 393, 390, 360, 323, 306, 293, 284, 228,
    202, 184, 163, 149, 113, 86, 77, 46, 27, 511].map
      wordOfNat).toFinset

theorem explicitCode_card : explicitCode.card = 20 := by
  decide +kernel

theorem explicitCode_isCode : IsCode 4 explicitCode := by
  unfold IsCode
  decide +kernel

/-- Finite separation at length 9, distance 4: a nonlinear code with
20 words exists, while every linear code has at most 16.  This does not
settle the asymptotic rate question. -/
theorem finite_separation_nine_four :
    (∃ C : Finset (Word 9), C.card = 20 ∧ IsCode 4 C) ∧
    ∀ C : Submodule (ZMod 2) (Word 9), IsLinearCode 4 C →
      Nat.card C ≤ 16 :=
  ⟨⟨explicitCode, explicitCode_card, explicitCode_isCode⟩,
    fun _ hC => linearCode_nine_four_card_le hC⟩

theorem main_subcase :
    (∀ {n : ℕ} {C : Finset (Word n)}, IsCode 3 C →
      C.card * (n + 1) ≤ 2 ^ n) ∧
    (∃ C : Finset (Word 9), C.card = 20 ∧ IsCode 4 C) ∧
    ∀ C : Submodule (ZMod 2) (Word 9), IsLinearCode 4 C →
      Nat.card C ≤ 16 :=
  ⟨fun hC => hamming_bound hC, finite_separation_nine_four.1,
    finite_separation_nine_four.2⟩

#print axioms dist_triangle
#print axioms hamming_bound
#print axioms singleton_bound
#print axioms card_linearCode_eq_pow
#print axioms linearCode_nine_four_card_le
#print axioms explicitCode_card
#print axioms explicitCode_isCode
#print axioms finite_separation_nine_four
#print axioms main_subcase

end NonlinearCodes
