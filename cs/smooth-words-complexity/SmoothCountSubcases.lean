import Mathlib.Tactic

/-!
# smooth-words-complexity — subcases (explicitly non-progress)

Stated problem: a finite word on letters `1, 2` with no three equal
letters in a row has derivative the word of its run lengths,
omitting a first or last run of length one; a word is smooth if it
and all its derivatives are of this kind.  Is the number of smooth
words of length `n` at most a constant times `n^r` with
`r = log 3 / log (3/2) = 2.709...`?

Own explicit definitions below; not claimed as a proof of the posed
target.  The polynomial upper bound is untouched: no counting bound
of the stated form is proved.

Genuine attempt (side probe, smooth112_search.py, not formalised):
exact enumeration of smooth words by length `1..24`:
`2,4,6,10,14,18,26,34,42,50,62,78,94,110,126,142,162,186,218,250,
282,314,346,378`.  The ratio count/`n^r` decreases from `0.234` at
`n=4` to `0.069` at `n=24`; doubling exponents
`log2(count(2n)/count(n))` are `1.77, 2.12, 2.06, 2.32, 2.28` for
`n=4,6,8,10,12`, below `r = 2.709` at these sizes but far from a
proof.  At `n=20` derivative lengths are `11,12,13`
(counts `8,140,102`) and derivative depths `5,6` (counts `154,96`).

Proved subcases, explicitly non-progress: trimming a run-length
list changes length and sum by at most two and is reversible up to
an optional leading/trailing `1` (`exists_trim_decomp`, the
four-possibilities counting shadow); run lengths sum to the word
length (`runs_sum`), each run has length at least one, and there
are at most as many runs as letters; the derivative has length at
most `n`, entry sum between `n-2` and `n`, entries in `1..2` for a
no-triple word, and length at least `(n-2)/2`
(`deriv_length_ge_of_noTriple`); the derivative of a smooth word
is smooth.  `main_subcase` combines these.
-/
namespace SmoothCount
def runsAux : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | a, c, [] => [(a, c)]
  | a, c, x :: t => if x = a then runsAux a (c + 1) t else (a, c) :: runsAux x 1 t
def runs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: t => runsAux x 1 t
def dropHeadOne : List ℕ → List ℕ
  | 1 :: t => t
  | l => l
def dropLastOne (l : List ℕ) : List ℕ :=
  match l.reverse with | 1 :: t => t.reverse | _ => l
def trim (l : List ℕ) : List ℕ := dropLastOne (dropHeadOne l)
def deriv (w : List ℕ) : List ℕ := trim ((runs w).map Prod.snd)
def NoTriple (w : List ℕ) : Prop :=
  (∀ x ∈ w, x = 1 ∨ x = 2) ∧ ∀ p ∈ runs w, p.2 ≤ 2
def Smooth (w : List ℕ) : Prop := ∀ k : ℕ, NoTriple (deriv^[k] w)

theorem dropHeadOne_length_le (l : List ℕ) : (dropHeadOne l).length ≤ l.length := by
  cases l with
  | nil => simp [dropHeadOne]
  | cons x t => by_cases hx : x = 1 <;> simp [dropHeadOne, hx]
theorem dropHeadOne_sum_le (l : List ℕ) : (dropHeadOne l).sum ≤ l.sum := by
  cases l with
  | nil => simp [dropHeadOne]
  | cons x t => by_cases hx : x = 1 <;> simp [dropHeadOne, hx]
theorem mem_dropHeadOne {x : ℕ} {l : List ℕ} (h : x ∈ dropHeadOne l) : x ∈ l := by
  cases l with
  | nil => simp [dropHeadOne] at h
  | cons y t =>
    by_cases hy : y = 1
    · subst hy; simp [dropHeadOne] at h ⊢; exact Or.inr h
    · simpa [dropHeadOne, hy] using h
theorem exists_dropHeadOne_decomp (l : List ℕ) :
    ∃ a : List ℕ, (a = [] ∨ a = [1]) ∧ l = a ++ dropHeadOne l := by
  cases l with
  | nil => exact ⟨[], Or.inl rfl, rfl⟩
  | cons x t =>
    by_cases hx : x = 1
    · subst hx; exact ⟨[1], Or.inr rfl, rfl⟩
    · exact ⟨[], Or.inl rfl, by simp [dropHeadOne, hx]⟩

theorem dropLastOne_length_le (l : List ℕ) : (dropLastOne l).length ≤ l.length := by
  unfold dropLastOne
  cases h : l.reverse with
  | nil => simp
  | cons y s =>
    by_cases hy : y = 1
    · subst hy
      have hl : l.length = s.length + 1 := by
        have := congrArg List.length h; simpa using this
      simp [hl]
    · simp [hy]
theorem dropLastOne_sum_le (l : List ℕ) : (dropLastOne l).sum ≤ l.sum := by
  unfold dropLastOne
  cases h : l.reverse with
  | nil => simp
  | cons y s =>
    by_cases hy : y = 1
    · subst hy
      have hl : l.sum = s.sum + 1 := by
        have h1 : l.reverse.sum = (1 :: s).sum := congrArg List.sum h
        have := h1; simp [List.sum_reverse] at this ⊢; omega
      simp [List.sum_reverse, hl]
    · simp [hy]
theorem mem_dropLastOne {x : ℕ} {l : List ℕ} (h : x ∈ dropLastOne l) : x ∈ l := by
  unfold dropLastOne at h
  cases hrev : l.reverse with
  | nil => simpa [hrev] using h
  | cons y s =>
    by_cases hy : y = 1
    · subst hy
      rw [hrev] at h
      simp only at h
      have hx : x ∈ s.reverse := h
      have : x ∈ s := List.mem_reverse.mp hx
      have : x ∈ l.reverse := by rw [hrev]; simp [this]
      exact List.mem_reverse.mp this
    · rw [hrev] at h; simpa [hy] using h
theorem exists_dropLastOne_decomp (l : List ℕ) :
    ∃ b : List ℕ, (b = [] ∨ b = [1]) ∧ l = dropLastOne l ++ b := by
  unfold dropLastOne
  cases h : l.reverse with
  | nil =>
    have : l = [] := by simpa using congrArg List.reverse h
    subst this; exact ⟨[], Or.inl rfl, rfl⟩
  | cons y s =>
    by_cases hy : y = 1
    · subst hy
      refine ⟨[1], Or.inr rfl, ?_⟩
      have hl : l = s.reverse ++ [1] := by
        have := congrArg List.reverse h; simpa using this
      simp [hl]
    · refine ⟨[], Or.inl rfl, ?_⟩
      simp [hy]

theorem trim_length_le (l : List ℕ) : (trim l).length ≤ l.length :=
  le_trans (dropLastOne_length_le _) (dropHeadOne_length_le l)
theorem trim_sum_le (l : List ℕ) : (trim l).sum ≤ l.sum :=
  le_trans (dropLastOne_sum_le _) (dropHeadOne_sum_le l)
theorem mem_trim {x : ℕ} {l : List ℕ} (h : x ∈ trim l) : x ∈ l :=
  mem_dropHeadOne (mem_dropLastOne h)
theorem exists_trim_decomp (l : List ℕ) :
    ∃ a b : List ℕ, (a = [] ∨ a = [1]) ∧ (b = [] ∨ b = [1]) ∧
      l = a ++ trim l ++ b := by
  obtain ⟨a, ha, h1⟩ := exists_dropHeadOne_decomp l
  obtain ⟨b, hb, h2⟩ := exists_dropLastOne_decomp (dropHeadOne l)
  refine ⟨a, b, ha, hb, ?_⟩
  calc l = a ++ dropHeadOne l := h1
    _ = a ++ (trim l ++ b) := congrArg (fun t => a ++ t) h2
    _ = a ++ trim l ++ b := by rw [List.append_assoc]
theorem trim_length_ge (l : List ℕ) : l.length ≤ (trim l).length + 2 := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_trim_decomp l
  have hlen : l.length = a.length + (trim l).length + b.length := by
    have := congrArg List.length h; simpa [List.length_append, Nat.add_assoc] using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hlen ⊢ <;> omega
theorem trim_sum_ge (l : List ℕ) : l.sum ≤ (trim l).sum + 2 := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_trim_decomp l
  have hsum : l.sum = a.sum + (trim l).sum + b.sum := by
    have := congrArg List.sum h; simpa [List.sum_append, Nat.add_assoc] using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hsum ⊢ <;> omega

theorem runsAux_sum (a c : ℕ) (t : List ℕ) :
    ((runsAux a c t).map Prod.snd).sum = c + t.length := by
  induction t generalizing a c with
  | nil => simp [runsAux]
  | cons x t ih =>
    unfold runsAux
    by_cases hx : x = a
    · simp [hx, ih]; omega
    · simp [hx, ih]; omega
theorem runsAux_pos {a c : ℕ} (hc : 1 ≤ c) (t : List ℕ) :
    ∀ p ∈ runsAux a c t, 1 ≤ p.2 := by
  induction t generalizing a c with
  | nil => intro p hp; simp [runsAux] at hp; subst hp; exact hc
  | cons x t ih =>
    intro p hp
    unfold runsAux at hp
    by_cases hx : x = a
    · simp [hx] at hp; exact ih (by omega) p hp
    · simp [hx] at hp
      rcases hp with rfl | hp
      · exact hc
      · exact ih le_rfl p hp
theorem runsAux_length_le (a c : ℕ) (t : List ℕ) :
    (runsAux a c t).length ≤ t.length + 1 := by
  induction t generalizing a c with
  | nil => simp [runsAux]
  | cons x t ih =>
    unfold runsAux
    by_cases hx : x = a
    · simp [hx]; have := ih (a := a) (c := c + 1); omega
    · simp [hx]; have := ih (a := x) (c := 1); omega

theorem runs_sum (w : List ℕ) : ((runs w).map Prod.snd).sum = w.length := by
  cases w with
  | nil => rfl
  | cons x t => simp [runs, runsAux_sum, Nat.add_comm]
theorem runs_pos (w : List ℕ) : ∀ p ∈ runs w, 1 ≤ p.2 := by
  cases w with
  | nil => intro p hp; simp [runs] at hp
  | cons x t => intro p hp; exact runsAux_pos le_rfl t p hp
theorem runs_length_le (w : List ℕ) : (runs w).length ≤ w.length := by
  cases w with
  | nil => simp [runs]
  | cons x t =>
    have := runsAux_length_le x 1 t
    simp [runs] at this ⊢; omega

theorem deriv_length_le (w : List ℕ) : (deriv w).length ≤ w.length := by
  unfold deriv
  calc (trim ((runs w).map Prod.snd)).length
      ≤ ((runs w).map Prod.snd).length := trim_length_le _
    _ = (runs w).length := by simp
    _ ≤ w.length := runs_length_le w
theorem deriv_sum_le (w : List ℕ) : (deriv w).sum ≤ w.length := by
  unfold deriv
  calc (trim ((runs w).map Prod.snd)).sum
      ≤ ((runs w).map Prod.snd).sum := trim_sum_le _
    _ = w.length := runs_sum w
theorem deriv_sum_ge (w : List ℕ) : w.length ≤ (deriv w).sum + 2 := by
  unfold deriv
  have h := trim_sum_ge ((runs w).map Prod.snd)
  rw [runs_sum] at h; exact h
theorem mem_deriv {x : ℕ} {w : List ℕ} (h : x ∈ deriv w) :
    ∃ p ∈ runs w, p.2 = x := by
  have := mem_trim h
  simpa [deriv] using this
theorem deriv_entry_le_two {w : List ℕ} (h : NoTriple w) :
    ∀ x ∈ deriv w, x ≤ 2 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_deriv hx
  exact h.2 p hp
theorem deriv_entry_pos {w : List ℕ} : ∀ x ∈ deriv w, 1 ≤ x := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_deriv hx
  exact runs_pos w p hp
/-- Counting shadow: run lengths are recovered from the derivative
up to an optional leading/trailing `1` (four possibilities). -/
theorem exists_runs_decomp (w : List ℕ) :
    ∃ a b : List ℕ, (a = [] ∨ a = [1]) ∧ (b = [] ∨ b = [1]) ∧
      (runs w).map Prod.snd = a ++ deriv w ++ b :=
  exists_trim_decomp _
theorem length_le_two_mul_runs {w : List ℕ} (h : NoTriple w) :
    w.length ≤ 2 * (runs w).length := by
  have hsum := runs_sum w
  have hle : ((runs w).map Prod.snd).sum ≤ 2 * ((runs w).map Prod.snd).length := by
    have := List.sum_le_card_nsmul ((runs w).map Prod.snd) 2 (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact h.2 p hp)
    simpa [smul_eq_mul, mul_comm] using this
  simp at hle
  omega
theorem deriv_length_ge_of_noTriple {w : List ℕ} (h : NoTriple w) :
    w.length ≤ 2 * (deriv w).length + 2 := by
  have h1 : (deriv w).sum ≤ 2 * (deriv w).length := by
    have := List.sum_le_card_nsmul (deriv w) 2 (fun x hx => deriv_entry_le_two h x hx)
    simpa [smul_eq_mul, mul_comm] using this
  have h2 := deriv_sum_ge w
  omega
theorem smooth_deriv {w : List ℕ} (h : Smooth w) : Smooth (deriv w) := by
  intro k
  have := h (k + 1)
  rwa [Function.iterate_succ_apply] at this
theorem noTriple_of_smooth {w : List ℕ} (h : Smooth w) : NoTriple w := by
  simpa using h 0
theorem smooth_length_recursion {w : List ℕ} (h : Smooth w) :
    (deriv w).length ≤ w.length ∧ w.length ≤ 2 * (deriv w).length + 2 ∧
    (deriv w).sum ≤ w.length ∧ w.length ≤ (deriv w).sum + 2 :=
  ⟨deriv_length_le w, deriv_length_ge_of_noTriple (noTriple_of_smooth h),
   deriv_sum_le w, deriv_sum_ge w⟩
theorem main_subcase (w : List ℕ) (h : Smooth w) :
    Smooth (deriv w) ∧ (deriv w).length ≤ w.length ∧
    w.length ≤ 2 * (deriv w).length + 2 ∧
    ∃ a b : List ℕ, (a = [] ∨ a = [1]) ∧ (b = [] ∨ b = [1]) ∧
      (runs w).map Prod.snd = a ++ deriv w ++ b :=
  ⟨smooth_deriv h, deriv_length_le w,
   deriv_length_ge_of_noTriple (noTriple_of_smooth h), exists_runs_decomp w⟩
end SmoothCount
#print axioms SmoothCount.trim_length_le
#print axioms SmoothCount.exists_trim_decomp
#print axioms SmoothCount.runs_sum
#print axioms SmoothCount.deriv_length_le
#print axioms SmoothCount.deriv_sum_ge
#print axioms SmoothCount.deriv_entry_le_two
#print axioms SmoothCount.exists_runs_decomp
#print axioms SmoothCount.length_le_two_mul_runs
#print axioms SmoothCount.smooth_length_recursion
#print axioms SmoothCount.main_subcase
