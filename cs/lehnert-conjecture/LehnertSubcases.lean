import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# lehnert-conjecture — non-progress subcases (entry 551)

Own explicit definitions.  Lehnert's conjecture — every
co-context-free group embeds in Thompson's group `V` — is
untouched; no embedding proof and no obstruction is given
here.  Catalogue known: every finitely generated subgroup
of `V` is co-context-free.

Proved shadows: word evaluation composes over concatenation
and is preserved by homomorphisms; an injective homomorphism
reflects identity and non-identity of word values, so the
non-identity word language pulls back exactly along an
embedding; every group embeds in its own permutation group
(Cayley), in particular finite groups embed in a finite
symmetric group, the leaf-permutation subgroups of `V`;
permutations have finite order; a finite group recognises
its non-identity words with a finite-state run whose state
is the current product; dyadic leaves at depth `k` number
`2 ^ k` and their permutations `Nat.factorial (2 ^ k)`.
-/

namespace LehnertSubcases

variable {G H : Type*} [Group G] [Group H]

/-- Evaluate a word over a group: the product of its letters. -/
def evalWord (w : List G) : G := w.prod

theorem evalWord_nil : evalWord ([] : List G) = 1 := rfl

theorem evalWord_singleton (a : G) : evalWord [a] = a := by
  simp [evalWord]

theorem evalWord_append (u v : List G) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  simp [evalWord, List.prod_append]

theorem evalWord_map (f : G →* H) (w : List G) :
    evalWord (w.map f) = f (evalWord w) := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
      have ih' : (w.map f).prod = f w.prod := ih
      simp only [List.map_cons, evalWord, List.prod_cons, map_mul, ih']

/-- The non-identity word language (co-context-free shadow). -/
def NonIdWords (G : Type*) [Group G] : Set (List G) :=
  {w | evalWord w ≠ 1}

theorem mem_nonIdWords_map_iff (f : G →* H) (hf : Function.Injective f)
    (w : List G) :
    w.map f ∈ NonIdWords H ↔ w ∈ NonIdWords G := by
  simp only [NonIdWords, Set.mem_ofPred_eq, evalWord_map]
  constructor
  · intro h hw
    apply h
    rw [hw, map_one]
  · intro h hw
    apply h
    have := hf (a₁ := evalWord w) (a₂ := 1) (by rw [hw, map_one])
    exact this

theorem evalWord_map_eq_one_iff (f : G →* H) (hf : Function.Injective f)
    (w : List G) :
    evalWord (w.map f) = 1 ↔ evalWord w = 1 := by
  rw [evalWord_map]
  constructor
  · intro h
    exact hf (by rw [h, map_one])
  · intro h
    rw [h, map_one]

/-- Cayley embedding of a group in its permutation group. -/
def cayley : G →* Equiv.Perm G where
  toFun a := Equiv.mulLeft a
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp

theorem cayley_injective : Function.Injective (cayley (G := G)) := by
  intro a b h
  have h1 := Equiv.Perm.ext_iff.mp h 1
  simpa [cayley] using h1

theorem exists_embedding_perm :
    ∃ f : G →* Equiv.Perm G, Function.Injective f :=
  ⟨cayley, cayley_injective⟩

/-- Finite-state run recognising non-identity words of a
finite group: the state is the product so far. -/
def run (s : G) (w : List G) : G := w.foldl (· * ·) s

theorem run_nil (s : G) : run s [] = s := rfl

theorem run_append (s : G) (u v : List G) :
    run s (u ++ v) = run (run s u) v := by
  simp [run, List.foldl_append]

theorem run_one_eq_evalWord (w : List G) :
    run 1 w = evalWord w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [run_append, ih]
      simp [run, evalWord, List.prod_append]

theorem mem_nonIdWords_iff_run_ne_one (w : List G) :
    w ∈ NonIdWords G ↔ run 1 w ≠ 1 := by
  rw [run_one_eq_evalWord]
  rfl

/-- Dyadic leaves at depth `k`. -/
abbrev DyadicLeaf (k : ℕ) := Fin k → Bool

theorem card_dyadicLeaf (k : ℕ) :
    Fintype.card (DyadicLeaf k) = 2 ^ k := by
  simp

theorem card_perm_dyadicLeaf (k : ℕ) :
    Fintype.card (Equiv.Perm (DyadicLeaf k)) = Nat.factorial (2 ^ k) := by
  rw [Fintype.card_perm, card_dyadicLeaf]

omit [Group G] in
theorem perm_pow_card_eq_one [Fintype G] [DecidableEq G] (σ : Equiv.Perm G) :
    σ ^ Fintype.card (Equiv.Perm G) = 1 :=
  pow_card_eq_one

omit [Group G] in
theorem exists_pos_pow_perm_eq_one [Fintype G] [DecidableEq G] (σ : Equiv.Perm G) :
    ∃ n : ℕ, 0 < n ∧ σ ^ n = 1 :=
  ⟨Fintype.card (Equiv.Perm G), Fintype.card_pos, pow_card_eq_one⟩

theorem main_subcase :
    (∃ f : G →* Equiv.Perm G, Function.Injective f) ∧
    (∀ (f : G →* H), Function.Injective f → ∀ w : List G,
      (w.map f ∈ NonIdWords H ↔ w ∈ NonIdWords G)) ∧
    (∀ k : ℕ, Fintype.card (Equiv.Perm (DyadicLeaf k)) = Nat.factorial (2 ^ k)) :=
  ⟨exists_embedding_perm,
   fun f hf w => mem_nonIdWords_map_iff f hf w,
   card_perm_dyadicLeaf⟩

#print axioms evalWord_append
#print axioms evalWord_map
#print axioms mem_nonIdWords_map_iff
#print axioms evalWord_map_eq_one_iff
#print axioms cayley_injective
#print axioms exists_embedding_perm
#print axioms run_append
#print axioms run_one_eq_evalWord
#print axioms mem_nonIdWords_iff_run_ne_one
#print axioms card_dyadicLeaf
#print axioms card_perm_dyadicLeaf
#print axioms perm_pow_card_eq_one
#print axioms exists_pos_pow_perm_eq_one
#print axioms main_subcase

end LehnertSubcases
