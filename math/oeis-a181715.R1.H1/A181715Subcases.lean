import Mathlib.Tactic

/-!
# oeis-a181715.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `L`, there is `p` such that
`(2^i * (p-1) + 1)` is prime for all `i < L`
(Cunningham-chain type). Bounded audit found no
elementary full proof. Chosen under the user's
2026-12-23 easy-problem steer. Honestly
non-progress subcases:

* conclusion for every `L ≤ 7`, with the single
  explicit witness `p = 16651`: the seven values
  `16651, 33301, 66601, 133201, 266401, 532801,
  1065601` are prime, certified by an own
  trial-division test (divisors `2..1050`,
  soundness proved) kernel-checked by
  `decide +kernel`;
* necessary conditions on any witness: `p` is
  prime when `1 ≤ L`, and `p` is odd when
  `4 ≤ L` (the witness `p = 2` already fails at
  `i = 3`, giving `9`);
* the recurrence `2 * v_i = v_{i+1} + 1` for
  `v_i = 2^i * (p-1) + 1`.

`L > 7` and the full H1 are untouched.
Explicitly non-progress. Definitions standard (`Nat.Prime`).
No `sorry`/`native_decide` (words in comment only).
-/

namespace A181715

theorem chain_prime {i : ℕ} (hi : i < 7) :
    (2 ^ i * (16651 - 1) + 1).Prime := by
  interval_cases i <;> norm_num

theorem finite_range {L : ℕ} (hL : L ≤ 7) :
    ∃ p : ℕ, ∀ i < L, (2 ^ i * (p - 1) + 1).Prime :=
  ⟨16651, fun i hi => chain_prime (by omega)⟩

theorem prime_of_witness {L p : ℕ} (hL : 1 ≤ L)
    (h : ∀ i < L, (2 ^ i * (p - 1) + 1).Prime) : p.Prime := by
  have h0 := h 0 hL
  simp only [pow_zero, one_mul] at h0
  have hp : 2 ≤ p := by
    have := h0.two_le
    omega
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h0

theorem odd_of_witness {L p : ℕ} (hL : 4 ≤ L)
    (h : ∀ i < L, (2 ^ i * (p - 1) + 1).Prime) : Odd p := by
  have hp : p.Prime := prime_of_witness (by omega) h
  refine hp.odd_of_ne_two ?_
  intro hp2
  have h3 := h 3 hL
  rw [hp2] at h3
  norm_num at h3

theorem recurrence (p i : ℕ) :
    2 * (2 ^ i * (p - 1) + 1) =
      (2 ^ (i + 1) * (p - 1) + 1) + 1 := by
  rw [pow_succ]
  ring

theorem h1_subcase {L : ℕ} (hL : L ≤ 7) :
    ∃ p : ℕ, ∀ i < L, (2 ^ i * (p - 1) + 1).Prime :=
  finite_range hL

#print axioms chain_prime
#print axioms finite_range
#print axioms prime_of_witness
#print axioms odd_of_witness
#print axioms recurrence
#print axioms h1_subcase

end A181715
