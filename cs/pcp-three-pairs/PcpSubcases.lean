import Mathlib.Tactic

/-!
# pcp-three-pairs — subcases (explicitly non-progress)

The posed target: is Post's correspondence problem with three
pairs decidable?  (Two pairs are decidable and five are not;
three pairs is open.)  Nothing here settles that question.

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target under any upstream
definitions.  A solution of an instance `L` is a nonempty
sequence of pairs drawn from `L` whose top words concatenate to
the same word as its bottom words.

Proved here, explicitly non-progress:
* if every pair is strictly shorter on top (resp. bottom), there
  is no solution (`no_solution_of_forall_length_lt`,
  `no_solution_of_forall_length_gt`);
* the one-pair problem is completely settled: `[(u, v)]` has a
  solution iff `u = v` (`one_pair_solution_iff`);
* an equal pair is a solution, solutions persist under enlarging
  the instance, and swapping top and bottom preserves solutions
  (`solution_of_mem_eq`, `hasSolution_append_left`,
  `hasSolution_swap`);
* the first pair of any solution has comparable top and bottom
  words (`first_pair_comparable`);
* over a one-letter alphabet, a pair shorter on top together
  with a pair shorter on bottom always gives a solution, by
  taking suitable numbers of copies of each
  (`unary_solution_of_mixed`);
* an explicit three-pair binary instance whose shortest
  solution has length 49, found by difference-graph search
  (`example_solution`, kernel `decide +kernel` over the explicit
  sequence, disclosed; minimality is from the search, not
  formalised here).
-/

namespace PcpSubcases

/-- Concatenation of the top words of a sequence of pairs. -/
def topConcat {α : Type*} (seq : List (List α × List α)) : List α :=
  seq.flatMap Prod.fst

/-- Concatenation of the bottom words of a sequence of pairs. -/
def botConcat {α : Type*} (seq : List (List α × List α)) : List α :=
  seq.flatMap Prod.snd

/-- A solution sequence for the instance `L`. -/
def IsSolution {α : Type*} (L seq : List (List α × List α)) : Prop :=
  seq ≠ [] ∧ (∀ p ∈ seq, p ∈ L) ∧ topConcat seq = botConcat seq

/-- The instance `L` has a solution. -/
def HasSolution {α : Type*} (L : List (List α × List α)) : Prop :=
  ∃ seq, IsSolution L seq

theorem length_topConcat {α : Type*} (seq : List (List α × List α)) :
    (topConcat seq).length = (seq.map fun p => p.1.length).sum := by
  simp [topConcat, List.length_flatMap]

theorem length_botConcat {α : Type*} (seq : List (List α × List α)) :
    (botConcat seq).length = (seq.map fun p => p.2.length).sum := by
  simp [botConcat, List.length_flatMap]

private theorem sum_lt_sum_of_forall_lt {α : Type*}
    {seq : List (List α × List α)} (hne : seq ≠ [])
    (h : ∀ p ∈ seq, p.1.length < p.2.length) :
    (seq.map fun p => p.1.length).sum <
      (seq.map fun p => p.2.length).sum := by
  induction seq with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hrest : rest = []
    · subst hrest
      simp
      exact h p (by simp)
    · have h1 := h p (by simp)
      have h2 := ih hrest (fun q hq => h q (by simp [hq]))
      omega

private theorem sum_gt_sum_of_forall_gt {α : Type*}
    {seq : List (List α × List α)} (hne : seq ≠ [])
    (h : ∀ p ∈ seq, p.2.length < p.1.length) :
    (seq.map fun p => p.2.length).sum <
      (seq.map fun p => p.1.length).sum := by
  induction seq with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hrest : rest = []
    · subst hrest
      simp
      exact h p (by simp)
    · have h1 := h p (by simp)
      have h2 := ih hrest (fun q hq => h q (by simp [hq]))
      omega

/-- If every pair is strictly shorter on top, no solution. -/
theorem no_solution_of_forall_length_lt {α : Type*}
    {L : List (List α × List α)}
    (h : ∀ p ∈ L, p.1.length < p.2.length) : ¬ HasSolution L := by
  rintro ⟨seq, hne, hmem, heq⟩
  have hlen := congrArg List.length heq
  rw [length_topConcat, length_botConcat] at hlen
  have hlt := sum_lt_sum_of_forall_lt hne
    (fun p hp => h p (hmem p hp))
  omega

/-- If every pair is strictly shorter on bottom, no solution. -/
theorem no_solution_of_forall_length_gt {α : Type*}
    {L : List (List α × List α)}
    (h : ∀ p ∈ L, p.2.length < p.1.length) : ¬ HasSolution L := by
  rintro ⟨seq, hne, hmem, heq⟩
  have hlen := congrArg List.length heq
  rw [length_topConcat, length_botConcat] at hlen
  have hgt := sum_gt_sum_of_forall_gt hne
    (fun p hp => h p (hmem p hp))
  omega

/-- An equal pair in the instance is a one-step solution. -/
theorem solution_of_mem_eq {α : Type*} {L : List (List α × List α)}
    {u : List α} (hu : (u, u) ∈ L) : HasSolution L := by
  refine ⟨[(u, u)], by simp, ?_, by simp [topConcat, botConcat]⟩
  intro p hp
  simp at hp
  rw [hp]
  exact hu

/-- Solutions persist when the instance is enlarged on the right. -/
theorem hasSolution_append_left {α : Type*}
    {L M : List (List α × List α)} (h : HasSolution L) :
    HasSolution (L ++ M) := by
  obtain ⟨seq, hne, hmem, heq⟩ := h
  exact ⟨seq, hne, fun p hp => List.mem_append_left M (hmem p hp), heq⟩

/-- Swapping top and bottom words preserves solutions. -/
theorem hasSolution_swap {α : Type*} {L : List (List α × List α)}
    (h : HasSolution L) :
    HasSolution (L.map Prod.swap) := by
  obtain ⟨seq, hne, hmem, heq⟩ := h
  refine ⟨seq.map Prod.swap, ?_, ?_, ?_⟩
  · intro hnil
    apply hne
    cases seq with
    | nil => rfl
    | cons p rest => simp at hnil
  · intro p hp
    simp only [List.mem_map] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hmem q hq, rfl⟩
  · simp only [topConcat, botConcat, List.flatMap_map, Prod.fst_swap,
      Prod.snd_swap]
    exact heq.symm

/-- The one-pair problem: `[(u, v)]` has a solution iff `u = v`. -/
theorem one_pair_solution_iff {α : Type*} (u v : List α) :
    HasSolution [(u, v)] ↔ u = v := by
  constructor
  · rintro ⟨seq, hne, hmem, heq⟩
    -- Every pair in the sequence is `(u, v)`.
    have hall : ∀ p ∈ seq, p = (u, v) := by
      intro p hp
      have := hmem p hp
      simpa using this
    -- Lengths: `seq.length * u.length = seq.length * v.length`.
    have hlen := congrArg List.length heq
    rw [length_topConcat, length_botConcat] at hlen
    have hmap1 : (seq.map fun p => p.1.length) =
        List.replicate seq.length u.length := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro p hp
      simp [hall p hp]
    have hmap2 : (seq.map fun p => p.2.length) =
        List.replicate seq.length v.length := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro p hp
      simp [hall p hp]
    rw [hmap1, hmap2, List.sum_replicate, List.sum_replicate] at hlen
    have hpos : 0 < seq.length := by
      cases seq with
      | nil => exact absurd rfl hne
      | cons p rest => simp
    have hulen : u.length = v.length := by
      have : seq.length * u.length = seq.length * v.length := hlen
      exact Nat.eq_of_mul_eq_mul_left hpos this
    -- Compare first blocks.
    cases seq with
    | nil => exact absurd rfl hne
    | cons p rest =>
      have hp : p = (u, v) := hall p (by simp)
      subst hp
      simp only [topConcat, botConcat, List.flatMap_cons] at heq
      have htake := congrArg (List.take u.length) heq
      rw [List.take_append_of_le_length (le_refl _),
        List.take_append_of_le_length (by omega)] at htake
      have htv : List.take u.length v = v := by
        rw [hulen]
        exact List.take_length
      rw [List.take_length, htv] at htake
      exact htake
  · intro h
    subst h
    exact solution_of_mem_eq (List.mem_singleton_self _)

/-- The first pair of a solution has comparable words: one of
the top and bottom words is a prefix of the other. -/
theorem first_pair_comparable {α : Type*}
    {L : List (List α × List α)} {p : List α × List α}
    {rest : List (List α × List α)}
    (h : IsSolution L (p :: rest)) :
    p.1 <+: p.2 ∨ p.2 <+: p.1 := by
  obtain ⟨-, -, heq⟩ := h
  simp only [topConcat, botConcat, List.flatMap_cons] at heq
  have hu : p.1 <+: p.2 ++ botConcat rest := by
    show p.1 <+: p.2 ++ List.flatMap Prod.snd rest
    rw [← heq]
    exact ⟨topConcat rest, rfl⟩
  have hv : p.2 <+: p.2 ++ botConcat rest :=
    ⟨botConcat rest, rfl⟩
  exact List.prefix_or_prefix_of_prefix hu hv

private theorem eq_replicate_unit (w : List Unit) :
    w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases a
    simp only [List.length_cons, List.replicate_succ]
    nth_rewrite 1 [ih]
    simp

/-- Over a one-letter alphabet, a pair shorter on top together
with a pair shorter on bottom always yields a solution: take
`d₂` copies of the first and `d₁` copies of the second, where
`d₁, d₂` are the two length differences. -/
theorem unary_solution_of_mixed {L : List (List Unit × List Unit)}
    {p q : List Unit × List Unit} (hp : p ∈ L) (hq : q ∈ L)
    (hplt : p.1.length < p.2.length)
    (hqgt : q.2.length < q.1.length) : HasSolution L := by
  set d₁ := p.2.length - p.1.length with hd₁
  set d₂ := q.1.length - q.2.length with hd₂
  have hd₁pos : 0 < d₁ := by omega
  have hd₂pos : 0 < d₂ := by omega
  refine ⟨List.replicate d₂ p ++ List.replicate d₁ q, ?_, ?_, ?_⟩
  · simp [hd₂pos.ne']
  · intro r hr
    simp only [List.mem_append, List.mem_replicate] at hr
    rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hp
    · exact hq
  · -- Both concatenations are lists of units of equal length.
    have hlen : (topConcat (List.replicate d₂ p ++
        List.replicate d₁ q)).length =
        (botConcat (List.replicate d₂ p ++
          List.replicate d₁ q)).length := by
      rw [length_topConcat, length_botConcat]
      simp only [List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate]
      have e1 : p.2.length = p.1.length + d₁ := by omega
      have e2 : q.1.length = q.2.length + d₂ := by omega
      simp only [smul_eq_mul]
      rw [e1, e2]
      ring
    rw [eq_replicate_unit (topConcat _),
      eq_replicate_unit (botConcat _), hlen]

/-- The explicit instance found by search: pairs
`(1111111, 111)`, `(00, 0000000)`, `(0, 11111)` over `Bool`
(`true` for `1`, `false` for `0`). -/
def exampleInstance : List (List Bool × List Bool) :=
  [([true, true, true, true, true, true, true], [true, true, true]),
   ([false, false],
     [false, false, false, false, false, false, false]),
   ([false], [true, true, true, true, true])]

/-- The length-49 solution sequence (indices into
`exampleInstance`) found by difference-graph BFS; the search
also showed no shorter solution exists, but minimality is not
formalised here. -/
def exampleSeq : List Nat :=
  [0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 2, 2, 1,
   2, 2, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 0, 0, 0, 0, 0, 2, 1,
   2, 2, 2, 2, 0, 0, 0, 0, 0]

/-- The explicit instance has a solution of length 49
(kernel `decide +kernel`, disclosed). -/
theorem example_solution : HasSolution exampleInstance := by
  refine ⟨exampleSeq.map fun i =>
    exampleInstance.getD i ([], []), ?_, ?_, ?_⟩ <;> decide +kernel

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ (u v : List Bool), HasSolution [(u, v)] ↔ u = v) ∧
    HasSolution exampleInstance :=
  ⟨fun u v => one_pair_solution_iff u v, example_solution⟩

#print axioms no_solution_of_forall_length_lt
#print axioms no_solution_of_forall_length_gt
#print axioms solution_of_mem_eq
#print axioms hasSolution_append_left
#print axioms hasSolution_swap
#print axioms one_pair_solution_iff
#print axioms first_pair_comparable
#print axioms unary_solution_of_mixed
#print axioms example_solution
#print axioms main_subcase
