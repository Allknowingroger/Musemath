import Mathlib.Tactic

/-!
# b2-tcs-6586 — subcases (explicitly non-progress)

Stated problem: deterministic linear-time static dictionaries
(construction of a static dictionary / perfect hash function for a
given key set in deterministic linear time).  Own explicit
definitions below; not claimed as a proof of the posed target.  No
construction algorithm, running-time bound or lower bound is proved;
only elementary counting / lookup shadows of the model.

Genuine attempt (side probe, dict115_search.py, not formalised):
single-level FKS-style random hashing `((a*x mod p) mod m)` needed
mean 108.6 trials to be collision-free at `n = 16, m = 32` and hit a
5000-trial cap at `n = 64, m = 128` and above (the injective
proportion `n!/n^n` is already `2.3e-8` at `n = 20`), so naive
one-level perfect hashing is not a linear construction; greedy
bucket displacement succeeded in 0/30 trials at load 1.0
(`n = 100, 500, 2000`) and at most 10/30 at load 0.9; randomised
cuckoo hashing succeeded in 39–47/50 trials at load 0.45–0.49 but
with rehashing on failure.  No deterministic linear-time
construction and no lower bound was found.

Proved subcases, explicitly non-progress: a hash function injective
on a key set `S` into `m` slots forces `S.card ≤ m`
(`card_le_of_injOn`), so `m < S.card` forces a collision
(`exists_collision_of_card_gt`); a table storing each key at its
hash slot answers lookups correctly (`lookup_eq_of_mem`) and never
reports a non-key as present when its entries come from `S`
(`mem_of_lookup_eq`); an injective `b`-bit encoding forces
`S.card ≤ 2 ^ b` (`card_le_pow_two_of_injOn`), the same bound for
`t` binary probe outcomes (`card_le_pow_two_of_probes`); adding a
common displacement in `ZMod m` preserves collisions exactly
(`add_eq_add_iff`), so displacement alone cannot separate keys with
equal base hash; a perfect assignment of keys to exactly `S.card`
slots exists abstractly (`exists_bijection_keys_slots`), with no
construction or running time; the number of hash functions
`Fin n → Fin m` is `m ^ n` (`card_hash_functions`).
`main_subcase` combines the slot bound, collision and lookup facts.
-/
namespace Dictionary

variable {α : Type*}

/-- A collision-free hash into `m` slots needs at least as many slots
as keys. -/
theorem card_le_of_injOn {S : Finset α} {m : ℕ} {h : α → Fin m}
    (hinj : Set.InjOn h S) : S.card ≤ m := by
  have := Finset.card_le_card_of_injOn h
    (fun x _ => Finset.mem_univ (h x)) hinj
  simpa using this

/-- Fewer slots than keys forces two distinct keys to collide. -/
theorem exists_collision_of_card_gt {S : Finset α} {m : ℕ}
    (h : α → Fin m) (hm : m < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ h x = h y := by
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn h S := by
    intro x hx y hy hxy
    by_contra hne
    exact hcon x hx y hy hne hxy
  exact absurd (card_le_of_injOn hinj) (not_le.mpr hm)

/-- Lookup in a table storing each key at its hash slot succeeds. -/
theorem lookup_eq_of_mem {S : Finset α} {m : ℕ} {h : α → Fin m}
    {t : Fin m → Option α} (ht : ∀ x ∈ S, t (h x) = some x)
    {x : α} (hx : x ∈ S) : t (h x) = some x :=
  ht x hx

/-- A table whose entries all come from `S` never reports a non-key
as present at its own hash slot. -/
theorem mem_of_lookup_eq {S : Finset α} {m : ℕ} {h : α → Fin m}
    {t : Fin m → Option α}
    (ht : ∀ s y, t s = some y → y ∈ S) {x : α}
    (hx : t (h x) = some x) : x ∈ S :=
  ht (h x) x hx

/-- An injective `b`-bit encoding of the key set needs `2 ^ b`
codewords at least the number of keys. -/
theorem card_le_pow_two_of_injOn {S : Finset α} {b : ℕ}
    {e : α → Fin b → Bool} (hinj : Set.InjOn e S) :
    S.card ≤ 2 ^ b := by
  have h := Finset.card_le_card_of_injOn e
    (fun x _ => Finset.mem_univ (e x)) hinj
  simpa [Fintype.card_fun] using h

/-- The same bound phrased for `t` binary probe outcomes that
distinguish every pair of keys. -/
theorem card_le_pow_two_of_probes {S : Finset α} {t : ℕ}
    {probe : α → Fin t → Bool}
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → probe x ≠ probe y) :
    S.card ≤ 2 ^ t := by
  apply card_le_pow_two_of_injOn
  intro x hx y hy hxy
  by_contra hne
  exact hdist x hx y hy hne hxy

/-- Adding a common displacement modulo `m` preserves collisions
exactly: displacement alone cannot separate equal base hashes. -/
theorem add_eq_add_iff {m : ℕ} (a b d : ZMod m) :
    a + d = b + d ↔ a = b :=
  add_left_injective d |>.eq_iff.symm.trans (by simp [add_comm])

/-- Abstractly, keys can be assigned bijectively to exactly
`S.card` slots; this gives no construction or running time. -/
theorem exists_bijection_keys_slots (S : Finset α) :
    ∃ f : {x // x ∈ S} → Fin S.card, Function.Bijective f := by
  have hcard : Fintype.card {x // x ∈ S} = S.card := by
    simp
  exact ⟨Fintype.equivFinOfCardEq hcard,
    (Fintype.equivFinOfCardEq hcard).bijective⟩

/-- There are exactly `m ^ n` hash functions from `n` keys to `m`
slots. -/
theorem card_hash_functions (n m : ℕ) :
    Fintype.card (Fin n → Fin m) = m ^ n := by
  simp

theorem main_subcase {S : Finset α} {m : ℕ} {h : α → Fin m}
    {t : Fin m → Option α} (hinj : Set.InjOn h S)
    (ht : ∀ x ∈ S, t (h x) = some x)
    (hentries : ∀ s y, t s = some y → y ∈ S) :
    S.card ≤ m ∧ (∀ x ∈ S, t (h x) = some x) ∧
      (∀ x, t (h x) = some x → x ∈ S) :=
  ⟨card_le_of_injOn hinj, ht, fun _x hx => mem_of_lookup_eq hentries hx⟩

#print axioms card_le_of_injOn
#print axioms exists_collision_of_card_gt
#print axioms lookup_eq_of_mem
#print axioms mem_of_lookup_eq
#print axioms card_le_pow_two_of_injOn
#print axioms card_le_pow_two_of_probes
#print axioms add_eq_add_iff
#print axioms exists_bijection_keys_slots
#print axioms card_hash_functions
#print axioms main_subcase

end Dictionary
