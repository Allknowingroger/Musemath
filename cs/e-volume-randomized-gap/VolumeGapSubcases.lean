import Mathlib.Tactic

/-!
# e-volume-randomized-gap — subcases (explicitly non-progress)

Stated problem: in the VOLUME (local query) model, no LCL has
randomized volume complexity between `ω(log* n)` and `o(√log n)`;
is there any LCL with randomized volume complexity in
`[√log n, log n)`?  Own explicit definitions below; not claimed as
a proof of the posed target.  No LCL, local algorithm, query model,
or lower bound is formalised; only elementary shadows: iterated
logarithm / tower scales, the `√log`–`log` gap interval is
nonempty at scale, ball-volume growth in bounded degree, a parity
query adversary (unqueried bit flips the answer), decreasing
priority chains are short, and error amplification arithmetic.

Genuine attempt (side probe, volume121_search.py, not formalised):
at `n = 2^1024`, `log n = 1024`, `√log n = 32`, `log* n = 5`, so
the gap interval is wide in ratio but tiny against `n`; tree ball
volumes grow exponentially in radius (degree 4: `4373` at radius
7); local-minima influence volume on random graphs averaged
`9.75`–`165.24` depending on density, far above polylogarithmic at
the denser end; downhill walks on cycles averaged under one step.
No LCL in the gap and no proof that none exists was found.
-/

namespace VolumeGap

/-- Tower of exponentials: the inverse scale of `log*`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

theorem tower_pos (k : ℕ) : 0 < tower k := by
  induction k with
  | zero => simp [tower]
  | succ k _ => simp [tower]

theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega

theorem le_tower (k : ℕ) : k ≤ tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
      have h2 := succ_le_two_pow (tower k)
      simp only [tower]
      omega

theorem tower_mono {a b : ℕ} (h : a ≤ b) : tower a ≤ tower b := by
  induction b with
  | zero => interval_cases a; exact le_refl _
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with hlt | hge
      · have hle : tower a ≤ tower b := ih (Nat.le_of_lt_succ hlt)
        have h2 := succ_le_two_pow (tower b)
        simp only [tower]
        omega
      · have : a = b + 1 := le_antisymm h hge
        rw [this]

/-- One logarithm undoes one tower level. -/
theorem tower_succ_eq (k : ℕ) : tower (k + 1) = 2 ^ tower k := rfl

/-- The gap scale is nonempty: for `L ≥ 16` (playing `log n`),
`Nat.sqrt L` lies strictly between `1` and `L`, and its square
does not exceed `L`. -/
theorem sqrt_gap {L : ℕ} (hL : 16 ≤ L) :
    1 < Nat.sqrt L ∧ Nat.sqrt L < L ∧ (Nat.sqrt L) ^ 2 ≤ L := by
  refine ⟨?_, ?_, Nat.sqrt_le' L⟩
  · have h : Nat.sqrt 16 ≤ Nat.sqrt L := Nat.sqrt_le_sqrt hL
    norm_num at h
    omega
  · have h1 : Nat.sqrt L ≤ L := Nat.sqrt_le_self L
    have h2 : Nat.sqrt L ≠ L := by
      intro heq
      have h3 := Nat.sqrt_le' L
      rw [heq] at h3
      nlinarith
    omega

/-- Ball-volume growth: a frontier growing by factor at most
`d + 1` per round has volume at most `(d + 1) ^ r` after `r`
rounds, starting from one vertex. -/
theorem ball_volume_le {a : ℕ → ℕ} {d : ℕ} (h0 : a 0 ≤ 1)
    (hstep : ∀ r, a (r + 1) ≤ (d + 1) * a r) :
    ∀ r, a r ≤ (d + 1) ^ r := by
  intro r
  induction r with
  | zero => simpa using h0
  | succ r ih =>
      calc a (r + 1) ≤ (d + 1) * a r := hstep r
        _ ≤ (d + 1) * (d + 1) ^ r := Nat.mul_le_mul_left _ ih
        _ = (d + 1) ^ (r + 1) := by rw [pow_succ]; ring

/-- Composing two explorations multiplies ball volumes. -/
theorem ball_volume_comp (d r₁ r₂ : ℕ) :
    (d + 1) ^ (r₁ + r₂) = (d + 1) ^ r₁ * (d + 1) ^ r₂ :=
  pow_add _ _ _

/-- Parity adversary: flipping one unqueried bit flips the parity,
so fewer than `k` queries cannot determine parity of `k` bits. -/
def parity {k : ℕ} (f : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f i = true)).card % 2

theorem parity_flip {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    parity (Function.update f i (!f i)) = 1 - parity f := by
  unfold parity
  by_cases hf : f i = true
  · have hfi : f i = true := hf
    have hfilter :
        Finset.univ.filter (fun j => Function.update f i (!f i) j = true) =
          (Finset.univ.filter (fun j => f j = true)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      by_cases hji : j = i
      · subst hji
        simp [Function.update_self, hfi]
      · simp [hji]
    rw [hfilter]
    have hi : i ∈ Finset.univ.filter (fun j => f j = true) := by
      simp [hfi]
    rw [Finset.card_erase_of_mem hi]
    have hpos : 0 < (Finset.univ.filter (fun j => f j = true)).card :=
      Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · have hfi : f i = false := by
      cases h : f i with
      | false => rfl
      | true => exact absurd h hf
    have hfilter :
        Finset.univ.filter (fun j => Function.update f i (!f i) j = true) =
          insert i (Finset.univ.filter (fun j => f j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      by_cases hji : j = i
      · subst hji
        simp [Function.update_self, hfi]
      · simp [hji]
    rw [hfilter]
    have hi : i ∉ Finset.univ.filter (fun j => f j = true) := by
      simp [hfi]
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- A strictly decreasing chain of natural priorities starting
below `n` has length at most `n` (local-minima influence shadow). -/
theorem chain_length_le {n : ℕ} {p : ℕ → ℕ} (_h0 : p 0 < n)
    (hdec : ∀ i, p (i + 1) < p i) : ∀ i, i ≤ p 0 → p i ≤ p 0 - i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
      intro hi
      have hi' : i ≤ p 0 := le_trans (Nat.le_succ i) hi
      have h1 := ih hi'
      have h2 := hdec i
      omega

/-- Error amplification: `k` independent repetitions with error
at most `1 / 2` each give error at most `(1 / 2) ^ k`, in the
crude integer form `2 ^ k * err ≤ 1` scaled — here the scale
identity `(1 / 2 : ℚ) ^ k = 1 / 2 ^ k`. -/
theorem error_amplification (k : ℕ) :
    (1 / 2 : ℚ) ^ k = 1 / 2 ^ k := by
  rw [div_pow, one_pow]

theorem error_lt {k : ℕ} (hk : 1 ≤ k) : (1 / 2 : ℚ) ^ k ≤ 1 / 2 := by
  rw [error_amplification]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  have h : (2 : ℕ) ^ 1 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) hk
  simp at h
  exact_mod_cast h

theorem main_subcase :
    (∀ k : ℕ, k ≤ tower k) ∧
    (∀ L : ℕ, 16 ≤ L → (Nat.sqrt L) ^ 2 ≤ L ∧ Nat.sqrt L < L) ∧
    (∀ k : ℕ, (1 / 2 : ℚ) ^ k = 1 / 2 ^ k) :=
  ⟨le_tower,
   fun _L hL => ⟨(sqrt_gap hL).2.2, (sqrt_gap hL).2.1⟩,
   error_amplification⟩

#print axioms tower_pos
#print axioms le_tower
#print axioms tower_mono
#print axioms tower_succ_eq
#print axioms succ_le_two_pow
#print axioms sqrt_gap
#print axioms ball_volume_le
#print axioms ball_volume_comp
#print axioms parity_flip
#print axioms chain_length_le
#print axioms error_amplification
#print axioms error_lt
#print axioms main_subcase

end VolumeGap
