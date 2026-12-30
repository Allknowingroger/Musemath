import Mathlib.Tactic

/-!
# e-telephone-broadcast-approx — subcases (explicitly non-progress)

Stated problem: is there a constant-factor approximation algorithm
for telephone broadcasting (minimum number of rounds for an informed
source to inform all vertices, each informed vertex calling at most
one neighbour per round)?  Known: an `O(log n / log log n)`
approximation, `3 - ε` hardness, constant factor for bounded
pathwidth and factor 2 on cacti.

Own explicit definitions below; not claimed as a proof of the posed
target.  No approximation algorithm and no hardness result is proved;
only elementary counting / reachability shadows of the model.

Genuine attempt (side probe, telephone114_search.py, not formalised):
exact optimum by BFS over informed subsets (matching transitions)
versus a max-outdegree greedy schedule on random connected graphs:
greedy/optimum mean 1.152 (max 1.667) at `n = 8`, 1.022 (max 1.250)
at `n = 10`, 1.056 / 1.006 (max 1.250) at `n = 12`.  Structured
cases: path and star on 12 vertices need 11 rounds, complete graph
4 (= `⌈log₂ 12⌉`), cycle 6, `3 × 4` grid 5, binary tree on 15
vertices greedy 6.  Random instances are far from the worst case and
no constant-factor guarantee or gap family was found.

Proved subcases, explicitly non-progress: a round in which newly
informed vertices are assigned injectively to previously informed
callers at most doubles the informed set (`card_le_two_mul_of_inj`);
iterating, `t` rounds inform at most `2 ^ t` times the initial set
(`card_le_pow_mul`), so informing `n` vertices from one source needs
`n ≤ 2 ^ t` (`le_pow_of_complete`); if more vertices are newly
informed than were informed, two share a caller
(`exists_shared_caller`); informed vertices are within walk distance
`t` of the source (`reachN_of_mem`); a one-at-a-time schedule gains
at most one vertex per round (`card_le_add_of_single`).
`main_subcase` combines these.
-/
namespace Telephone

variable {α : Type*} [DecidableEq α]

/-- One broadcast round: `S ⊆ T`, and every newly informed vertex
    has a caller in `S`, distinct new vertices having distinct
    callers, adjacent to them. -/
def Step (adj : α → α → Prop) (S T : Finset α) : Prop :=
  S ⊆ T ∧ ∃ f : α → α, (∀ v ∈ T \ S, f v ∈ S ∧ adj (f v) v) ∧
    Set.InjOn f (T \ S : Finset α)

/-- Walk of length at most `t` in `adj` from `src` to `v`. -/
inductive ReachN (adj : α → α → Prop) (src : α) : ℕ → α → Prop
  | zero : ReachN adj src 0 src
  | succ {t : ℕ} {u v : α} : ReachN adj src t u → adj u v →
      ReachN adj src (t + 1) v
  | mono {t : ℕ} {v : α} : ReachN adj src t v → ReachN adj src (t + 1) v

theorem card_le_two_mul_of_inj {S T : Finset α}
    (hST : S ⊆ T) (f : α → α)
    (hf : ∀ v ∈ T \ S, f v ∈ S) (hinj : Set.InjOn f (T \ S : Finset α)) :
    T.card ≤ 2 * S.card := by
  have h1 : (T \ S).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv; exact hf v hv
    · intro x hx y hy hxy; exact hinj hx hy hxy
  have h2 : T.card = S.card + (T \ S).card := by
    rw [← Finset.card_sdiff_add_card_eq_card hST]; omega
  omega

theorem card_step_le {adj : α → α → Prop} {S T : Finset α}
    (h : Step adj S T) : T.card ≤ 2 * S.card := by
  obtain ⟨hST, f, hf, hinj⟩ := h
  exact card_le_two_mul_of_inj hST f (fun v hv => (hf v hv).1) hinj

theorem card_le_pow_mul {adj : α → α → Prop} (S : ℕ → Finset α)
    (hstep : ∀ t, Step adj (S t) (S (t + 1))) (t : ℕ) :
    (S t).card ≤ 2 ^ t * (S 0).card := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc (S (t + 1)).card ≤ 2 * (S t).card := card_step_le (hstep t)
        _ ≤ 2 * (2 ^ t * (S 0).card) := by
            exact Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (t + 1) * (S 0).card := by ring

theorem le_pow_of_complete {adj : α → α → Prop} {n : ℕ}
    (S : ℕ → Finset α) (hstep : ∀ t, Step adj (S t) (S (t + 1)))
    (h0 : (S 0).card = 1) {t : ℕ} (ht : (S t).card = n) :
    n ≤ 2 ^ t := by
  have h := card_le_pow_mul S hstep t
  rw [h0, ht] at h; simpa using h

theorem exists_shared_caller {S T : Finset α} (_hST : S ⊆ T)
    (f : α → α) (hf : ∀ v ∈ T \ S, f v ∈ S)
    (hgt : S.card < (T \ S).card) :
    ∃ x ∈ T \ S, ∃ y ∈ T \ S, x ≠ y ∧ f x = f y := by
  by_contra h
  push Not at h
  have hinj : Set.InjOn f (T \ S : Finset α) := by
    intro x hx y hy hxy
    by_contra hne
    exact h x hx y hy hne hxy
  have h1 : (T \ S).card ≤ S.card :=
    Finset.card_le_card_of_injOn f (fun v hv => hf v hv)
      (fun x hx y hy hxy => hinj hx hy hxy)
  omega

omit [DecidableEq α] in
theorem reachN_mono {adj : α → α → Prop} {src v : α} {s t : ℕ}
    (h : ReachN adj src s v) (hst : s ≤ t) : ReachN adj src t v := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ReachN.mono ih

theorem reachN_of_mem {adj : α → α → Prop} {src : α}
    (S : ℕ → Finset α) (h0 : S 0 = {src})
    (hstep : ∀ t, Step adj (S t) (S (t + 1))) :
    ∀ t v, v ∈ S t → ReachN adj src t v := by
  intro t
  induction t with
  | zero =>
      intro v hv
      rw [h0] at hv
      simp only [Finset.mem_singleton] at hv
      rw [hv]; exact ReachN.zero
  | succ t ih =>
      intro v hv
      obtain ⟨hsub, f, hf, -⟩ := hstep t
      by_cases hvS : v ∈ S t
      · exact ReachN.mono (ih v hvS)
      · have hv' : v ∈ S (t + 1) \ S t := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
        obtain ⟨hcaller, hadj⟩ := hf v hv'
        exact ReachN.succ (ih (f v) hcaller) hadj

omit [DecidableEq α] in
theorem card_le_add_of_single (S : ℕ → Finset α)
    (h : ∀ t, (S (t + 1)).card ≤ (S t).card + 1) (t : ℕ) :
    (S t).card ≤ (S 0).card + t := by
  induction t with
  | zero => simp
  | succ t ih => have := h t; omega

theorem subset_mono {adj : α → α → Prop} (S : ℕ → Finset α)
    (hstep : ∀ t, Step adj (S t) (S (t + 1))) {s t : ℕ} (hst : s ≤ t) :
    S s ⊆ S t := by
  induction t, hst using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ t _ ih => exact Finset.Subset.trans ih (hstep t).1

theorem main_subcase {adj : α → α → Prop} {src : α} {n t : ℕ}
    (S : ℕ → Finset α) (h0 : S 0 = {src})
    (hstep : ∀ t, Step adj (S t) (S (t + 1)))
    (ht : (S t).card = n) :
    n ≤ 2 ^ t ∧ (∀ v ∈ S t, ReachN adj src t v) ∧ S 0 ⊆ S t := by
  refine ⟨?_, fun v hv => reachN_of_mem S h0 hstep t v hv,
    subset_mono S hstep (Nat.zero_le t)⟩
  apply le_pow_of_complete S hstep _ ht
  rw [h0]; simp

#print axioms card_le_two_mul_of_inj
#print axioms card_step_le
#print axioms card_le_pow_mul
#print axioms le_pow_of_complete
#print axioms exists_shared_caller
#print axioms reachN_of_mem
#print axioms card_le_add_of_single
#print axioms main_subcase

end Telephone
