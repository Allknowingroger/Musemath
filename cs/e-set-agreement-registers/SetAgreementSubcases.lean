import Mathlib.Tactic

/-!
# e-set-agreement-registers — subcases (explicitly non-progress)

Stated problem: for `n > k ≥ 1`, does every deterministic
obstruction-free one-shot `k`-set-agreement protocol for `n`
processes using only atomic read/write registers need at least
`n - k + 1` registers?  (`n - k + 1` suffice; a lower bound of
`⌊(n-1)/k⌋ + 1` is known.)

Own explicit definitions below; not claimed as a proof of the posed
target.  Whether `n - k + 1` is tight is untouched: no protocol
lower bound beyond elementary counting is proved.

Genuine attempt (side probe, setagree113_search.py, not formalised):
the known bound gap `⌊(n-1)/k⌋ + 1` to `n - k + 1` was tabulated
for `n ≤ 12` (e.g. `n = 12, k = 2`: 6 to 11; the bounds meet only
at `k = 1` and `k = n - 1`).  A toy one-write-then-read protocol
(decide own input if one's register still holds it, else the
minimum seen) was enumerated over all schedules for `n ≤ 5` and
sampled for larger `n`: it always allows `n` distinct decisions
(solo executions decide own inputs), so it is far from
`k`-set agreement for any `k < n`, regardless of register count.
No tight lower-bound argument and no protocol using fewer than
`n - k + 1` registers was found.  Disclosure: a first enumeration
run including `n = 6` was killed as too slow and replaced by the
bounded version.

Proved subcases, explicitly non-progress: decision values contained
in a finite set have cardinality at most that set's
(`card_decisions_le`); with at most `k < n` decision values two
processes collide (`exists_collision`); constant inputs with
validity give one decision value (`card_eq_one_of_const`); identity
(solo) decisions on distinct inputs give `n` values
(`card_id_decisions`), so solo-validity plus `k`-agreement forces
`n ≤ k` in that extreme (`le_of_solo`); first writes to `m`
registers have a register first-written by a fibre with
`n ≤ m * fibre` (`exists_fibre`); the bound arithmetic at the
extremes `k = 1`, `k = n - 1`, `k = n` and the division lower-bound
identity `k * (⌊(n-1)/k⌋) ≤ n - 1` (`lower_mul_le`).
`main_subcase` combines these.
-/
namespace SetAgreement

/-- Decision values of `d` on `n` processes. -/
def decisions {n : ℕ} {α : Type*} [DecidableEq α] (d : Fin n → α) : Finset α :=
  Finset.univ.image d

theorem card_decisions_le {n : ℕ} {α : Type*} [DecidableEq α]
    (d : Fin n → α) (s : Finset α) (h : ∀ i, d i ∈ s) :
    (decisions d).card ≤ s.card := by
  apply Finset.card_le_card
  intro x hx
  simp only [decisions, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx
  rw [← hi]; exact h i

theorem exists_collision {n k : ℕ} {α : Type*} [DecidableEq α]
    (d : Fin n → α) (hk : (decisions d).card ≤ k) (hkn : k < n) :
    ∃ i j, i ≠ j ∧ d i = d j := by
  by_contra h
  push Not at h
  have hinj : Function.Injective d := by
    intro i j hij
    by_contra hne
    exact h i j hne hij
  have : (decisions d).card = n := by
    simp [decisions, Finset.card_image_of_injective _ hinj]
  omega

theorem card_eq_one_of_const {n : ℕ} (hn : 0 < n) {α : Type*} [DecidableEq α]
    (d : Fin n → α) (v : α) (h : ∀ i, d i = v) :
    (decisions d).card = 1 := by
  have : decisions d = {v} := by
    ext x
    simp only [decisions, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩; rw [← hi, h i]
    · intro hx; exact ⟨⟨0, hn⟩, by rw [h ⟨0, hn⟩, hx]⟩
  rw [this]; simp

theorem card_id_decisions (n : ℕ) :
    (decisions (fun i : Fin n => i)).card = n := by
  simp [decisions]

/-- If every process can decide its own (distinct) input solo, then
`k`-agreement with `k` values forces `n ≤ k`. -/
theorem le_of_solo {n k : ℕ} (d : Fin n → Fin n)
    (hsolo : ∀ i, d i = i) (hk : (decisions d).card ≤ k) : n ≤ k := by
  have : decisions d = Finset.univ := by
    ext x; simp [decisions, hsolo]
  rw [this] at hk
  simpa using hk

/-- First-write pigeonhole: some register is first written by a
fibre of processes with `n ≤ m * (fibre size)`. -/
theorem exists_fibre {n m : ℕ} (hm : 0 < m) (f : Fin n → Fin m) :
    ∃ r : Fin m, n ≤ m * (Finset.univ.filter (fun i => f i = r)).card := by
  by_contra h
  push Not at h
  have hsum : ∑ r : Fin m, (Finset.univ.filter (fun i => f i = r)).card = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := Finset.univ) (f := f) (by simp)
    simpa using hcard.symm
  have hlt : ∑ r : Fin m, m * (Finset.univ.filter (fun i => f i = r)).card
      < ∑ _r : Fin m, n := by
    apply Finset.sum_lt_sum
    · intro r _; exact le_of_lt (h r)
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _, h ⟨0, hm⟩⟩
  rw [← Finset.mul_sum, hsum] at hlt
  simp at hlt

theorem upper_k_one {n : ℕ} (hn : 1 ≤ n) : n - 1 + 1 = n := by omega

theorem upper_k_pred {n : ℕ} (hn : 2 ≤ n) : n - (n - 1) + 1 = 2 := by omega

theorem upper_k_self (n : ℕ) : n - n + 1 = 1 := by omega

/-- The known lower bound `⌊(n-1)/k⌋ + 1` satisfies
`k * (bound - 1) ≤ n - 1`. -/
theorem lower_mul_le {n k : ℕ} : k * ((n - 1) / k) ≤ n - 1 :=
  Nat.mul_div_le _ _

theorem lt_of_registers_lt {n k m : ℕ} (h : m < n - k + 1) (hk : k ≤ n) :
    m + k ≤ n := by omega

theorem main_subcase {n k m : ℕ} (hm : 0 < m) (_hk : k ≤ n)
    (f : Fin n → Fin m) (d : Fin n → Fin n) (hsolo : ∀ i, d i = i) :
    (∃ r : Fin m, n ≤ m * (Finset.univ.filter (fun i => f i = r)).card) ∧
    ((decisions d).card ≤ k → n ≤ k) ∧
    k * ((n - 1) / k) ≤ n - 1 :=
  ⟨exists_fibre hm f, fun h => le_of_solo d hsolo h, lower_mul_le⟩

#print axioms card_decisions_le
#print axioms exists_collision
#print axioms card_eq_one_of_const
#print axioms card_id_decisions
#print axioms le_of_solo
#print axioms exists_fibre
#print axioms upper_k_one
#print axioms upper_k_pred
#print axioms upper_k_self
#print axioms lower_mul_le
#print axioms lt_of_registers_lt
#print axioms main_subcase

end SetAgreement
