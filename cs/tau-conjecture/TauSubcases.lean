import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
Non-progress subcases for `tau-conjecture`, under own explicit
definitions.  The posed question -- the Shub--Smale tau-conjecture,
that the number of distinct integer roots of a univariate integer
polynomial computed by a straight-line programme of length tau is
polynomially bounded in tau (catalogue known: open; implies
VP != VNP-type and P_C != NP_C separations, Buergisser) -- is
untouched.  What is proved here is only the elementary calculus
around it: integer roots are bounded by the degree, degree at most
doubles per gate so the trivial bound is exponential in tau, the
product of distinct linear factors has exactly its prescribed
integer roots, repeated squaring reaches exponential degree with
only two integer roots, and composition multiplies degrees.
-/

open Polynomial Finset

namespace TauSubcases

/-- The finset of distinct integer roots of an integer polynomial,
as a finset when the polynomial is nonzero. -/
noncomputable def intRoots (f : ℤ[X]) : Finset ℤ :=
  if _h : f = 0 then ∅ else f.roots.toFinset

theorem mem_intRoots {f : ℤ[X]} (hf : f ≠ 0) {n : ℤ} :
    n ∈ intRoots f ↔ f.eval n = 0 := by
  simp [intRoots, hf, mem_roots hf, IsRoot.def]

/-- Integer roots are bounded by the degree: the trivial bound
behind the tau-conjecture, exponential once degree is. -/
theorem card_intRoots_le_natDegree {f : ℤ[X]} (hf : f ≠ 0) :
    (intRoots f).card ≤ f.natDegree := by
  have h1 : (intRoots f).card ≤ Multiset.card f.roots := by
    rw [intRoots, dif_neg hf]
    exact Multiset.toFinset_card_le _
  exact le_trans h1 (card_roots' f)

/-- Degree at most doubles per straight-line gate: a gate-degree
sequence starting at most 1 and at most doubling stays below the
exponential bound. -/
theorem gate_degree_le {d : ℕ → ℕ} (h0 : d 0 ≤ 1)
    (hstep : ∀ i, d (i + 1) ≤ 2 * d i) : ∀ i, d i ≤ 2 ^ i := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
      calc d (i + 1) ≤ 2 * d i := hstep i
        _ ≤ 2 * 2 ^ i := by exact Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (i + 1) := by rw [pow_succ]; ring

/-- Combining the two: a polynomial whose degree obeys the gate
bound for tau gates has at most `2 ^ tau` integer roots.  This
exponential bound is all the elementary argument gives; the
conjecture asks for a polynomial one. -/
theorem card_intRoots_le_two_pow {f : ℤ[X]} (hf : f ≠ 0) {τ : ℕ}
    (hdeg : f.natDegree ≤ 2 ^ τ) :
    (intRoots f).card ≤ 2 ^ τ :=
  le_trans (card_intRoots_le_natDegree hf) hdeg

/-- The product of distinct linear factors has exactly the
prescribed integer roots. -/
theorem intRoots_prod_linear (s : Finset ℤ) :
    intRoots (∏ i ∈ s, (X - C i)) = s := by
  have hne : (∏ i ∈ s, (X - C i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact X_sub_C_ne_zero i
  ext n
  rw [mem_intRoots hne]
  simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem card_intRoots_prod_linear (s : Finset ℤ) :
    (intRoots (∏ i ∈ s, (X - C i))).card = s.card := by
  rw [intRoots_prod_linear]

/-- Repeated squaring: `X ^ (2 ^ k) - 1` has degree `2 ^ k`. -/
theorem natDegree_pow_two_sub_one (k : ℕ) :
    (X ^ (2 ^ k) - 1 : ℤ[X]).natDegree = 2 ^ k := by
  simpa using (natDegree_X_pow_sub_C (r := (1 : ℤ)) (n := 2 ^ k))

/-- But only two integer roots, however large the degree: degree
alone cannot force many integer roots. -/
theorem intRoots_pow_two_sub_one {k : ℕ} (hk : 1 ≤ k) :
    intRoots (X ^ (2 ^ k) - 1) = {1, -1} := by
  have hne : (X ^ (2 ^ k) - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  ext n
  rw [mem_intRoots hne]
  simp only [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hm : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have habs : |n| = 1 := by
      by_contra hne1
      have hge : 2 ≤ |n| := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp at h
        · have : 1 ≤ |n| := abs_pos.mpr hn
          omega
      have hpow : 2 ^ (2 ^ k) ≤ |n| ^ (2 ^ k) :=
        pow_le_pow_left₀ (by norm_num) hge _
      have h2 : (2 : ℤ) ≤ |n| ^ (2 ^ k) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 ^ k) := by
              apply pow_le_pow_right₀ (by norm_num) hm
          _ ≤ |n| ^ (2 ^ k) := hpow
      have : |n| ^ (2 ^ k) = 1 := by
        rw [← abs_pow, h]; norm_num
      omega
    rcases abs_choice n with h1 | h1
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · simp
    · have heven : Even (2 ^ k) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact ⟨2 ^ j, by rw [pow_succ]; ring⟩
      simp [heven.neg_pow]

theorem card_intRoots_pow_two_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (intRoots (X ^ (2 ^ k) - 1)).card = 2 := by
  rw [intRoots_pow_two_sub_one hk]
  decide

/-- Composition multiplies degrees (for a nonconstant inner
polynomial): the mechanism by which short programmes reach
exponential degree. -/
theorem natDegree_comp_mul {p q : ℤ[X]} (_hq : 0 < q.natDegree) :
    (p.comp q).natDegree = p.natDegree * q.natDegree :=
  natDegree_comp

/-- A constant polynomial has no integer roots unless it is zero. -/
theorem intRoots_C {c : ℤ} (hc : c ≠ 0) : intRoots (C c) = ∅ := by
  have hne : (C c : ℤ[X]) ≠ 0 := by simpa using hc
  ext n
  rw [mem_intRoots hne]
  simp [hc]

/-- Scaling by a nonzero constant does not change integer roots. -/
theorem intRoots_C_mul {c : ℤ} (hc : c ≠ 0) {f : ℤ[X]} (hf : f ≠ 0) :
    intRoots (C c * f) = intRoots f := by
  have hne : C c * f ≠ 0 :=
    mul_ne_zero (by simpa using hc) hf
  ext n
  rw [mem_intRoots hne, mem_intRoots hf]
  simp [hc]

/-- Scale arithmetic: a polynomial root bound `(τ + 1) ^ c` would
force `τ` to grow once the root count does; in particular
`(τ + 1) ^ c ≥ n` with `c ≤ τ` and `n ≥ 2` needs `τ ≥ 1`, and
the exponential trivial bound eventually dominates every fixed
polynomial bound. -/
theorem scale_window {τ c : ℕ} (hτ : 1 ≤ τ) :
    (τ + 1) ^ c ≤ 2 ^ (τ * c) := by
  calc (τ + 1) ^ c ≤ (2 ^ τ) ^ c := by
        apply pow_le_pow_left₀ (by omega)
        exact Nat.lt_two_pow_self
    _ = 2 ^ (τ * c) := by rw [← pow_mul]

theorem main_subcase :
    (∀ f : ℤ[X], f ≠ 0 → (intRoots f).card ≤ f.natDegree) ∧
    (∀ s : Finset ℤ, intRoots (∏ i ∈ s, (X - C i)) = s) ∧
    (∀ k : ℕ, 1 ≤ k → (intRoots (X ^ (2 ^ k) - 1)).card = 2) :=
  ⟨fun _ hf => card_intRoots_le_natDegree hf,
   intRoots_prod_linear,
   fun _ hk => card_intRoots_pow_two_sub_one hk⟩

#print axioms card_intRoots_le_natDegree
#print axioms gate_degree_le
#print axioms card_intRoots_le_two_pow
#print axioms intRoots_prod_linear
#print axioms card_intRoots_prod_linear
#print axioms natDegree_pow_two_sub_one
#print axioms intRoots_pow_two_sub_one
#print axioms card_intRoots_pow_two_sub_one
#print axioms natDegree_comp_mul
#print axioms intRoots_C
#print axioms intRoots_C_mul
#print axioms scale_window
#print axioms main_subcase

end TauSubcases
