import Mathlib.Tactic

/-!
# anti-recurrence-bounded — subcases (explicitly non-progress)

Stated problem: for a positive integral coefficient vector
`a = (a₁, …, aₖ)`, `k > 1`, the anti-recurrence sequence `A` and
its complementary sequence `B` partition the positive integers and
satisfy `Aₙ = ∑ⱼ aⱼ B_{k(n-1)+j}`.  With `τ = ∑ⱼ aⱼ`, is the
discrepancy `Aₙ - (kτ + 1)n` bounded (close to a straight line)?
This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target; boundedness in general is untouched.

Genuine attempt (double thinking time): finite-horizon stabilisation
constructed the sequences for all coefficient vectors with
`k ∈ {2,3,4}`, `aᵢ ≤ 5` (discrepancy ranges of width at most
14/18/23 over `n ≤ 300`) and for selected larger vectors to
`n = 5000`, where window ranges were stable; no growth was seen
and no general boundedness proof was found (side probes, summarised
in the evidence README).

Proved here, explicitly non-progress for the posed target: the
`A`-gap is at least `kτ`, so the discrepancy drops by at most `1`
per step (and at most `t` over `t` steps); a linear lower bound for
`A`; an upper `A`-gap bound from a uniform `B`-gap bound; and the
exact discrepancy identity in terms of the ranks
`t_m = B_{m+1} - (m+1)` (the number of `A`-terms below `B_{m+1}`
under complementarity).
-/

namespace AntiRec

variable {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}

/-- Coefficient sum `τ`. -/
def tau (a : Fin k → ℕ) : ℕ := ∑ j, a j

/-- Anti-recurrence relation, indices shifted so `A (n+1)` is the
`(n+1)`-st term: `A (n+1) = ∑ⱼ aⱼ B (k n + j + 1)`. -/
def Rec (a : Fin k → ℕ) (A B : ℕ → ℕ) : Prop :=
  ∀ n, A (n + 1) = ∑ j, a j * B (k * n + (j : ℕ) + 1)

/-- Discrepancy of the `(n+1)`-st term from the line of slope
`kτ + 1`. -/
def disc (a : Fin k → ℕ) (A : ℕ → ℕ) (n : ℕ) : ℤ :=
  (A (n + 1) : ℤ) - ((k * tau a + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ)

/-- A strictly monotone sequence of naturals grows by at least the
index increment. -/
theorem strictMono_add_le (hB : StrictMono B) (m t : ℕ) :
    B m + t ≤ B (m + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h1 : B (m + t) < B (m + t + 1) := hB (by omega)
      have h2 : m + (t + 1) = m + t + 1 := by ring
      rw [h2]
      omega

/-- The `A`-gap is at least `kτ`: each of the `k` block entries of
`B` advances by `k` indices, hence by at least `k` in value. -/
theorem gap_le (hrec : Rec a A B) (hB : StrictMono B) (n : ℕ) :
    A (n + 1) + k * tau a ≤ A (n + 2) := by
  rw [hrec n, hrec (n + 1)]
  have htau : k * tau a = ∑ j, k * a j := by
    rw [tau, Finset.mul_sum]
  rw [htau, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hidx : k * (n + 1) + (j : ℕ) + 1 = (k * n + (j : ℕ) + 1) + k := by ring
  rw [hidx]
  have h := strictMono_add_le hB (k * n + (j : ℕ) + 1) k
  have hmul : a j * (B (k * n + (j : ℕ) + 1) + k)
      ≤ a j * B (k * n + (j : ℕ) + 1 + k) := Nat.mul_le_mul_left _ h
  calc a j * B (k * n + (j : ℕ) + 1) + k * a j
      = a j * (B (k * n + (j : ℕ) + 1) + k) := by ring
    _ ≤ a j * B (k * n + (j : ℕ) + 1 + k) := hmul

/-- Hence the discrepancy drops by at most `1` per step. -/
theorem disc_drop (hrec : Rec a A B) (hB : StrictMono B) (n : ℕ) :
    disc a A n - 1 ≤ disc a A (n + 1) := by
  have h := gap_le hrec hB n
  unfold disc
  have h' : (A (n + 1) : ℤ) + (k * tau a : ℕ) ≤ (A (n + 2) : ℤ) := by
    exact_mod_cast h
  push_cast at h'
  have hidx : n + 1 + 1 = n + 2 := rfl
  rw [hidx]
  push_cast
  linarith

/-- The discrepancy drops by at most `t` over `t` steps. -/
theorem disc_drop_iter (hrec : Rec a A B) (hB : StrictMono B)
    (n t : ℕ) : disc a A n - t ≤ disc a A (n + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h := disc_drop hrec hB (n + t)
      have hidx : n + (t + 1) = (n + t) + 1 := by ring
      rw [hidx]
      push_cast
      linarith

/-- Linear lower bound: `A (n+1) ≥ A 1 + n * kτ`. -/
theorem lower_bound (hrec : Rec a A B) (hB : StrictMono B) (n : ℕ) :
    A 1 + n * (k * tau a) ≤ A (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := gap_le hrec hB n
      have hidx : n + 1 + 1 = n + 2 := rfl
      rw [hidx]
      calc A 1 + (n + 1) * (k * tau a)
          = (A 1 + n * (k * tau a)) + k * tau a := by ring
        _ ≤ A (n + 1) + k * tau a := Nat.add_le_add_right ih _
        _ ≤ A (n + 2) := h

/-- A uniform bound `G` on consecutive `B`-gaps bounds the growth
of `B` over any index increment. -/
theorem gapB_le {G : ℕ} (hG : ∀ m, B (m + 1) ≤ B m + G) (m t : ℕ) :
    B (m + t) ≤ B m + t * G := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h1 := hG (m + t)
      have hidx : m + (t + 1) = m + t + 1 := by ring
      rw [hidx]
      calc B (m + t + 1) ≤ B (m + t) + G := h1
        _ ≤ (B m + t * G) + G := Nat.add_le_add_right ih _
        _ = B m + (t + 1) * G := by ring

/-- Hence a uniform `B`-gap bound `G` bounds the `A`-gap by
`k * G * τ`. -/
theorem gap_upper (hrec : Rec a A B) {G : ℕ}
    (hG : ∀ m, B (m + 1) ≤ B m + G) (n : ℕ) :
    A (n + 2) ≤ A (n + 1) + k * G * tau a := by
  rw [hrec n, hrec (n + 1)]
  have htau : k * G * tau a = ∑ j, a j * (k * G) := by
    rw [tau, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [htau, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hidx : k * (n + 1) + (j : ℕ) + 1 = (k * n + (j : ℕ) + 1) + k := by ring
  rw [hidx]
  have h := gapB_le hG (k * n + (j : ℕ) + 1) k
  calc a j * B (k * n + (j : ℕ) + 1 + k)
      ≤ a j * (B (k * n + (j : ℕ) + 1) + k * G) := Nat.mul_le_mul_left _ h
    _ = a j * B (k * n + (j : ℕ) + 1) + a j * (k * G) := by ring

/-- Exact discrepancy identity in terms of the ranks
`t m = B (m+1) - (m+1)`, assumed in the form
`B (m+1) = (m+1) + t m` (under complementarity `t m` is the
number of `A`-terms below `B (m+1)`). -/
theorem disc_identity (hrec : Rec a A B) {t : ℕ → ℕ}
    (ht : ∀ m, B (m + 1) = (m + 1) + t m) (n : ℕ) :
    disc a A n
      = (∑ j, (a j : ℤ) * (t (k * n + (j : ℕ)) : ℤ))
        - (n + 1 : ℤ)
        + (∑ j, (a j : ℤ) * ((j : ℕ) + 1 : ℤ))
        - (k * tau a : ℕ) := by
  have hterm : ∀ j : Fin k,
      a j * B (k * n + (j : ℕ) + 1)
        = a j * (k * n) + a j * ((j : ℕ) + 1) + a j * t (k * n + (j : ℕ)) := by
    intro j
    have hidx : k * n + (j : ℕ) + 1 = (k * n + (j : ℕ)) + 1 := by ring
    rw [hidx, ht]
    ring
  have hA : A (n + 1)
      = tau a * (k * n) + (∑ j, a j * ((j : ℕ) + 1))
        + (∑ j, a j * t (k * n + (j : ℕ))) := by
    rw [hrec n, Finset.sum_congr rfl (fun j _ => hterm j),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [tau, Finset.sum_mul]
  unfold disc
  rw [hA]
  push_cast
  ring

/-- The all-ones coefficient vector in dimension two has `τ = 2`,
so the discrepancy slope is `5`. -/
theorem example_tau : tau ![1, 1] = 2 := by
  decide

/-- Combined subcase: gap lower bound, discrepancy drop bound and
the rank identity. -/
theorem main_subcase (hrec : Rec a A B) (hB : StrictMono B)
    {t : ℕ → ℕ} (ht : ∀ m, B (m + 1) = (m + 1) + t m) (n : ℕ) :
    A (n + 1) + k * tau a ≤ A (n + 2)
      ∧ disc a A n - 1 ≤ disc a A (n + 1)
      ∧ disc a A n
          = (∑ j, (a j : ℤ) * (t (k * n + (j : ℕ)) : ℤ))
            - (n + 1 : ℤ)
            + (∑ j, (a j : ℤ) * ((j : ℕ) + 1 : ℤ))
            - (k * tau a : ℕ) :=
  ⟨gap_le hrec hB n, disc_drop hrec hB n, disc_identity hrec ht n⟩

end AntiRec

#print axioms AntiRec.strictMono_add_le
#print axioms AntiRec.gap_le
#print axioms AntiRec.disc_drop
#print axioms AntiRec.disc_drop_iter
#print axioms AntiRec.lower_bound
#print axioms AntiRec.gapB_le
#print axioms AntiRec.gap_upper
#print axioms AntiRec.disc_identity
#print axioms AntiRec.example_tau
#print axioms AntiRec.main_subcase
