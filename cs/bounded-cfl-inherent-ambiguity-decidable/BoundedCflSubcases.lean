import Mathlib.Tactic

/-!
# bounded-cfl-inherent-ambiguity-decidable — subcases
(explicitly non-progress)

Stated problem: given a context-free grammar promised to
generate a bounded language (contained in `w₁*⋯wₖ*`), is it
decidable whether the language is inherently ambiguous?
Inherent ambiguity is undecidable for general CFLs; the
bounded case is the open core.

This file uses its own explicit definitions.  It is **not**
claimed as a proof of the posed target: no decidability
algorithm and no undecidability encoding is proved here, and
context-free grammars themselves are not formalised.

Genuine attempt (side probes, not formalised): for the
classical inherently ambiguous bounded language
`{a^i b^j c^k : i = j or j = k}` (bounded by `a*b*c*`), exact
counts give `61` words of length `60`, exactly one of them
(`a^20 b^20 c^20`) ambiguous under the natural union grammar;
ambiguity there is sparse, so finite-length ambiguity
censuses do not obviously decide inherent ambiguity.  Random
small grammars (400, three nonterminals, binary alphabet,
CYK parse counting to length 8): 184 were ambiguous within
the bound, first ambiguous length at most 5 in 165 of those,
but 216 showed no ambiguity up to length 8, which settles
nothing.  Exponent-tuple collisions for random blocks were
common once blocks share letters, so bounded presentations
are far from unique.  No decidability route and no
undecidability encoding found.

Proved subcases, explicitly non-progress (the polynomial
growth that boundedness gives, closure under subsets, and a
characterisation showing a finiteness restriction on parse
sets is essential: with unrestricted parse types no language
is inherently ambiguous, while with finite parse types
exactly the infinite languages are):

* `expand_length`: length of a block expansion;
* `bounded_count_le`: a language bounded by `k` nonempty
  blocks has at most `(n+1)^k` words of length `n`;
* `bounded_empty`, `bounded_singleton`, `bounded_subset`,
  `bounded_blockStar`: basic bounded languages;
* `ambiguous_iff`: ambiguity as two parses of one word;
* `not_inherentlyAmbiguous_unrestricted`: unrestricted
  parse types make inherent ambiguity impossible;
* `inherentlyAmbiguousFinite_iff_infinite`: with finite
  parse types, inherent ambiguity is exactly infinitude;
* `main_subcase`.
-/

namespace BoundedCfl

universe u

variable {α : Type u}

/-- Expansion of blocks `w` with exponents `e`:
`w₀^(e₀) ⋯ w_{k-1}^(e_{k-1})` concatenated. -/
def expand {k : ℕ} (w : Fin k → List α) (e : Fin k → ℕ) : List α :=
  (List.ofFn fun i => (List.replicate (e i) (w i)).flatten).flatten

theorem expand_length {k : ℕ} (w : Fin k → List α) (e : Fin k → ℕ) :
    (expand w e).length = ∑ i, e i * (w i).length := by
  simp [expand, List.length_flatten, List.sum_ofFn]

/-- A language is bounded if it is contained in
`w₀* ⋯ w_{k-1}*` for some blocks `w`. -/
def Bounded (L : Set (List α)) : Prop :=
  ∃ k : ℕ, ∃ w : Fin k → List α, ∀ x ∈ L, ∃ e : Fin k → ℕ, x = expand w e

theorem bounded_empty : Bounded (∅ : Set (List α)) :=
  ⟨0, fun i => i.elim0, fun x hx => absurd hx (Set.notMem_empty x)⟩

theorem bounded_singleton (x : List α) : Bounded ({x} : Set (List α)) := by
  refine ⟨1, fun _ => x, ?_⟩
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  refine ⟨fun _ => 1, ?_⟩
  rw [hy]
  simp [expand]

theorem bounded_subset {L M : Set (List α)} (h : L ⊆ M) (hM : Bounded M) :
    Bounded L := by
  obtain ⟨k, w, hw⟩ := hM
  exact ⟨k, w, fun x hx => hw x (h hx)⟩

/-- The block star `w₀* ⋯ w_{k-1}*` itself is bounded. -/
theorem bounded_blockStar {k : ℕ} (w : Fin k → List α) :
    Bounded {x | ∃ e : Fin k → ℕ, x = expand w e} :=
  ⟨k, w, fun _ hx => hx⟩

/-- Polynomial growth: at most `(n+1)^k` words of length `n`
in a language bounded by `k` nonempty blocks. -/
theorem bounded_count_le {k : ℕ} {w : Fin k → List α}
    (hw : ∀ i, w i ≠ []) {L : Set (List α)}
    (hL : ∀ x ∈ L, ∃ e : Fin k → ℕ, x = expand w e) (n : ℕ)
    (S : Finset (List α)) (hS : ∀ x ∈ S, x ∈ L ∧ x.length = n) :
    S.card ≤ (n + 1) ^ k := by
  classical
  calc S.card ≤ (Finset.univ.image fun e : Fin k → Fin (n + 1) =>
          expand w (fun i => (e i).val)).card := by
        refine Finset.card_le_card ?_
        intro x hx
        obtain ⟨hxL, hxlen⟩ := hS x hx
        obtain ⟨e, rfl⟩ := hL x hxL
        have he : ∀ i, e i ≤ n := by
          intro i
          have h1 : e i * (w i).length ≤ ∑ j, e j * (w j).length :=
            Finset.single_le_sum (f := fun j => e j * (w j).length) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          have h2 : 1 ≤ (w i).length := by
            cases hw' : w i with
            | nil => exact absurd hw' (hw i)
            | cons a t => simp
          rw [expand_length] at hxlen
          calc e i = e i * 1 := (mul_one _).symm
            _ ≤ e i * (w i).length := Nat.mul_le_mul_left _ h2
            _ ≤ n := by rw [← hxlen]; exact h1
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun i => ⟨e i, Nat.lt_succ_of_le (he i)⟩, rfl⟩
    _ ≤ (Finset.univ : Finset (Fin k → Fin (n + 1))).card :=
        Finset.card_image_le
    _ = (n + 1) ^ k := by simp

/-- An abstract grammar: a type of parses with a yield map.
Context-free structure is deliberately not imposed; the
point of the subcases below is which restrictions matter. -/
structure Grammar.{v} (α : Type u) where
  Parse : Type v
  yield : Parse → List α

/-- A grammar is ambiguous if two distinct parses yield the
same word. -/
def Ambiguous (G : Grammar.{u, u} α) : Prop :=
  ¬ Function.Injective G.yield

theorem ambiguous_iff (G : Grammar.{u, u} α) :
    Ambiguous G ↔ ∃ p q : G.Parse, p ≠ q ∧ G.yield p = G.yield q := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (fun p q hpq => by
      by_contra hne
      exact hc p q hne hpq)
  · rintro ⟨p, q, hne, hpq⟩ hinj
    exact hne (hinj hpq)

/-- Inherent ambiguity with unrestricted parse types. -/
def InherentlyAmbiguous (L : Set (List α)) : Prop :=
  ∀ G : Grammar.{u, u} α, Set.range G.yield = L → Ambiguous G

/-- With unrestricted parse types, no language is inherently
ambiguous: take parses to be the words themselves.  Some
finiteness restriction (as context-free grammars impose) is
essential. -/
theorem not_inherentlyAmbiguous_unrestricted (L : Set (List α)) :
    ¬ InherentlyAmbiguous L := by
  intro h
  let G : Grammar.{u, u} α := ⟨L, Subtype.val⟩
  have hrange : Set.range G.yield = L := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  exact h G hrange Subtype.val_injective

/-- Inherent ambiguity relative to grammars with finite
parse types. -/
def InherentlyAmbiguousFinite (L : Set (List α)) : Prop :=
  ∀ G : Grammar.{u, u} α, Finite G.Parse → Set.range G.yield = L → Ambiguous G

/-- With finite parse types, inherent ambiguity is exactly
infinitude of the language. -/
theorem inherentlyAmbiguousFinite_iff_infinite (L : Set (List α)) :
    InherentlyAmbiguousFinite L ↔ L.Infinite := by
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let G : Grammar.{u, u} α := ⟨L, Subtype.val⟩
    have hGfin : Finite G.Parse := hfin.fintype.finite
    have hrange : Set.range G.yield = L := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    exact h G hGfin hrange Subtype.val_injective
  · intro hinf G hfin hrange hinj
    have : Finite (Set.range G.yield) :=
      Finite.Set.finite_range G.yield
    rw [hrange] at this
    exact hinf this

theorem main_subcase :
    (∀ (L : Set (List α)), Bounded L →
      ∃ k : ℕ, ∃ w : Fin k → List α,
        ∀ x ∈ L, ∃ e : Fin k → ℕ, x = expand w e) ∧
    (∀ L : Set (List α), ¬ InherentlyAmbiguous L) ∧
    (∀ L : Set (List α),
      InherentlyAmbiguousFinite L ↔ L.Infinite) :=
  ⟨fun _ h => h, not_inherentlyAmbiguous_unrestricted,
    inherentlyAmbiguousFinite_iff_infinite⟩

#print axioms expand_length
#print axioms bounded_count_le
#print axioms bounded_singleton
#print axioms bounded_subset
#print axioms ambiguous_iff
#print axioms not_inherentlyAmbiguous_unrestricted
#print axioms inherentlyAmbiguousFinite_iff_infinite
#print axioms main_subcase

end BoundedCfl
