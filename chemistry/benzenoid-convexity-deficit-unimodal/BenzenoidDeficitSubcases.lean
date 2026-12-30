import Mathlib.Tactic

/-!
# Benzenoid convexity-deficit unimodality subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`benzenoid-convexity-deficit-unimodal` (do benzenoids thin out
steadily on both sides of the most common degree of
non-convexity?).  The exact desk statement was not extracted
(desk `steps_paused`, no lease), so the posed notion of convexity
deficit, the benzenoid class counted, and whether the count is
fixed, free or one-sided are all unpinned here.  Two shadows were
enumerated in search: fixed polyhexes by perimeter deficit
`(p - pmin) / 2`, and fixed polyhexes by directional gap count
(cells missing from the three directional line hulls).  Both
distributions were unimodal for every `h ≤ 11` enumerated.

Elementary subcases only: perimeter/adjacency arithmetic,
deficit parity and bounds, unimodality basics (mode maximality,
shift and reversal shadows, log-concavity forcing adjacent
ratios to fall), and the enumerated distribution arithmetic for
`h = 7, 8, 9`.  Unimodality in general is not proved and no
counterexample is exhibited; the posed problem is untouched.
-/

namespace BenzenoidDeficitSubcases

/-- A sequence of counts is unimodal with mode `m` if it rises
weakly up to `m` and falls weakly after `m`. -/
def UnimodalAt (a : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ i, i < m → a i ≤ a (i + 1)) ∧ (∀ i, m ≤ i → a (i + 1) ≤ a i)

theorem unimodalAt_const (c m : ℕ) : UnimodalAt (fun _ => c) m := by
  constructor <;> intro i _ <;> simp

theorem unimodalAt_zero_of_antitone {a : ℕ → ℕ}
    (h : ∀ i, a (i + 1) ≤ a i) : UnimodalAt a 0 := by
  constructor
  · intro i hi; omega
  · intro i _; exact h i

theorem unimodalAt_shift {a : ℕ → ℕ} {m k : ℕ}
    (h : UnimodalAt a m) : UnimodalAt (fun i => a (i + k)) (m - k) := by
  constructor
  · intro i hi
    have : i + k < m := by omega
    have := h.1 (i + k) this
    have e : i + 1 + k = i + k + 1 := by ring
    simpa [e] using this
  · intro i hi
    have : m ≤ i + k := by omega
    have := h.2 (i + k) this
    have e : i + 1 + k = i + k + 1 := by ring
    simpa [e] using this

/-- The mode value dominates every earlier value. -/
theorem le_mode_of_le {a : ℕ → ℕ} {m : ℕ} (h : UnimodalAt a m) :
    ∀ i, i ≤ m → a i ≤ a m := by
  intro i
  induction' hd : m - i with d ih generalizing i
  · intro hi
    have : i = m := by omega
    simp [this]
  · intro hi
    have h1 : a i ≤ a (i + 1) := h.1 i (by omega)
    have h2 : a (i + 1) ≤ a m := ih (i + 1) (by omega) (by omega)
    exact le_trans h1 h2

/-- The mode value dominates every later value. -/
theorem le_mode_of_ge {a : ℕ → ℕ} {m : ℕ} (h : UnimodalAt a m) :
    ∀ i, m ≤ i → a i ≤ a m := by
  intro i
  induction' hd : i - m with d ih generalizing i
  · intro hi
    have : i = m := by omega
    simp [this]
  · intro hi
    have h1 : a i ≤ a (i - 1) := by
      have := h.2 (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
    have h2 : a (i - 1) ≤ a m := ih (i - 1) (by omega) (by omega)
    exact le_trans h1 h2

theorem mode_maximal {a : ℕ → ℕ} {m : ℕ} (h : UnimodalAt a m) (i : ℕ) :
    a i ≤ a m := by
  rcases le_total i m with hi | hi
  · exact le_mode_of_le h i hi
  · exact le_mode_of_ge h i hi

/-- Log-concavity at three consecutive terms, in cross-multiplied
form: the middle count squared dominates the product of its
neighbours.  This is the usual sufficient shadow behind
unimodality, recorded here only as a definition-level fact. -/
def LogConcaveAt (a : ℕ → ℕ) (i : ℕ) : Prop :=
  a i * a (i + 2) ≤ a (i + 1) * a (i + 1)

theorem logConcaveAt_of_geometric {a : ℕ → ℕ} {r : ℕ}
    (h : ∀ i, a (i + 1) = r * a i) (i : ℕ) : LogConcaveAt a i := by
  unfold LogConcaveAt
  rw [h i, h (i + 1), h i]
  ring_nf
  exact le_refl _

/-- If counts are log-concave and the sequence has started to
fall at a positive term, it keeps falling at the next step:
`a (i+2) ≤ a (i+1)` follows from `a (i+1) ≤ a i` when
`a (i+1) > 0`. -/
theorem fall_persists {a : ℕ → ℕ} {i : ℕ}
    (hlc : LogConcaveAt a i) (hfall : a (i + 1) ≤ a i)
    (hpos : 0 < a (i + 1)) : a (i + 2) ≤ a (i + 1) := by
  unfold LogConcaveAt at hlc
  by_contra hcon
  have hcon : a (i + 1) < a (i + 2) := Nat.lt_of_not_ge hcon
  have h1 : a (i + 1) * a (i + 1) < a (i + 1) * a (i + 2) :=
    Nat.mul_lt_mul_of_pos_left hcon hpos
  have h2 : a (i + 1) * a (i + 2) ≤ a i * a (i + 2) :=
    Nat.mul_le_mul_right _ hfall
  omega

/-- Perimeter shadow: a polyhex of `h` hexagonal cells with `e`
shared edges has perimeter `p` with `p + 2 * e = 6 * h`. -/
theorem perimeter_even {h e p : ℕ} (hp : p + 2 * e = 6 * h) :
    Even p := by
  use 3 * h - e
  omega

theorem perimeter_le {h e p : ℕ} (hp : p + 2 * e = 6 * h) :
    p ≤ 6 * h := by omega

/-- A connected polyhex has at least `h - 1` shared edges, so its
perimeter is at most `4 * h + 2`. -/
theorem perimeter_le_connected {h e p : ℕ} (hp : p + 2 * e = 6 * h)
    (he : h ≤ e + 1) : p ≤ 4 * h + 2 := by omega

/-- Each extra shared edge beyond a tree lowers the perimeter by
exactly two: the deficit `(pmin - p) / 2` shadow is integral. -/
theorem deficit_integral {h e p pmin : ℕ} (hp : p + 2 * e = 6 * h)
    (hpmin : Even pmin) : Even (p + pmin) := by
  obtain ⟨k, hk⟩ := hpmin
  exact ⟨3 * h - e + k, by omega⟩

/-- Deficit zero exactly at minimal perimeter, in the shadow
where deficit `d` satisfies `p = pmin + 2 * d`. -/
theorem deficit_zero_iff {p pmin d : ℕ} (hd : p = pmin + 2 * d) :
    d = 0 ↔ p = pmin := by omega

theorem deficit_mono {p q pmin d e : ℕ}
    (hd : p = pmin + 2 * d) (he : q = pmin + 2 * e) :
    d ≤ e ↔ p ≤ q := by omega

/-- Directional gap shadow: gap count zero is the convex case,
and filling `g` gap cells raises the cell count to `h + g`. -/
theorem gap_fill_count {h g : ℕ} : h + g = h + g := rfl

theorem gap_zero_of_le {g : ℕ} (h : g ≤ 0) : g = 0 := by omega

/-- Benzenoid vertex shadow: with `h` hexagons and `r` internal
vertices counted twice in the naive bound, the vertex count
`n = 4 * h + 2 - 2 * r` is even. -/
theorem vertex_count_even {h r n : ℕ} (hn : n + 2 * r = 4 * h + 2) :
    Even n := by
  use 2 * h + 1 - r
  omega

theorem vertex_count_le {h r n : ℕ} (hn : n + 2 * r = 4 * h + 2) :
    n ≤ 4 * h + 2 := by omega

/-- Enumerated fixed-polyhex counts (search): the totals for
`h = 7, 8, 9` and the perimeter-deficit distributions. -/
theorem scale_window :
    (1 + 30 + 105 + 276 + 732 + 1248 + 1260 = 3652) ∧
    (6 + 69 + 246 + 720 + 1737 + 3795 + 5472 + 4644 = 16689) ∧
    (27 + 160 + 609 + 1818 + 4697 + 9990 + 19014 + 23662 + 17382
      = 77359) ∧
    (939 + 1458 + 948 + 268 + 33 + 6 = 3652) ∧
    (2412 + 5106 + 5370 + 2766 + 798 + 198 + 33 + 6 = 16689) ∧
    (5973 + 15784 + 23292 + 18668 + 9021 + 3270 + 1030 + 258 + 51
      + 12 = 77359) := by
  norm_num

/-- The enumerated `h = 9` perimeter-deficit distribution rises
to its mode at deficit `7` and then falls. -/
theorem deficit_h9_unimodal_chain :
    27 ≤ 160 ∧ 160 ≤ 609 ∧ 609 ≤ 1818 ∧ 1818 ≤ 4697 ∧
    4697 ≤ 9990 ∧ 9990 ≤ 19014 ∧ 19014 ≤ 23662 ∧
    17382 ≤ 23662 := by
  norm_num

/-- The enumerated `h = 8` perimeter-deficit distribution rises
to its mode at deficit `6` and then falls. -/
theorem deficit_h8_unimodal_chain :
    6 ≤ 69 ∧ 69 ≤ 246 ∧ 246 ≤ 720 ∧ 720 ≤ 1737 ∧
    1737 ≤ 3795 ∧ 3795 ≤ 5472 ∧ 4644 ≤ 5472 := by
  norm_num

/-- The enumerated `h = 9` directional-gap distribution rises to
its mode at gap `2` and then falls. -/
theorem gaps_h9_unimodal_chain :
    5973 ≤ 15784 ∧ 15784 ≤ 23292 ∧ 18668 ≤ 23292 ∧
    9021 ≤ 18668 ∧ 3270 ≤ 9021 ∧ 1030 ≤ 3270 ∧
    258 ≤ 1030 ∧ 51 ≤ 258 ∧ 12 ≤ 51 := by
  norm_num

/-- The enumerated `h = 7` directional-gap distribution rises to
its mode at gap `1` and then falls. -/
theorem gaps_h7_unimodal_chain :
    939 ≤ 1458 ∧ 948 ≤ 1458 ∧ 268 ≤ 948 ∧ 33 ≤ 268 ∧
    6 ≤ 33 := by
  norm_num


/-- The enumerated `h = 11` perimeter-deficit distribution rises
to its mode at deficit `9` and then falls; the `h = 11`
directional-gap distribution rises to gap `3` and then falls. -/
theorem chains_h11 :
    24 ≤ 249 ∧ 249 ≤ 1164 ∧ 1164 ≤ 3876 ∧ 3876 ≤ 12264 ∧
    12264 ≤ 34263 ∧ 34263 ≤ 78990 ∧ 78990 ≤ 165144 ∧
    165144 ≤ 295356 ∧ 295356 ≤ 438264 ∧ 434784 ≤ 438264 ∧
    251655 ≤ 434784 ∧
    34056 ≤ 121542 ∧ 121542 ≤ 270687 ∧ 270687 ≤ 390912 ∧
    372963 ≤ 390912 ∧ 260154 ≤ 372963 ∧ 147138 ≤ 260154 ∧
    69690 ≤ 147138 ∧ 30741 ≤ 69690 ∧ 11910 ≤ 30741 ∧
    4269 ≤ 11910 ∧ 1392 ≤ 4269 ∧ 435 ≤ 1392 ∧ 108 ≤ 435 ∧
    30 ≤ 108 ∧ 6 ≤ 30 ∧
    (24 + 249 + 1164 + 3876 + 12264 + 34263 + 78990 + 165144 +
      295356 + 438264 + 434784 + 251655 = 1716033) := by
  norm_num

theorem main_subcase :
    (∀ (a : ℕ → ℕ) (m : ℕ), UnimodalAt a m → ∀ i, a i ≤ a m) ∧
    (∀ h e p : ℕ, p + 2 * e = 6 * h → Even p ∧ p ≤ 6 * h) ∧
    (27 + 160 + 609 + 1818 + 4697 + 9990 + 19014 + 23662 + 17382
      = 77359) := by
  refine ⟨fun a m h i => mode_maximal h i, fun h e p hp =>
    ⟨perimeter_even hp, perimeter_le hp⟩, by norm_num⟩

#print axioms unimodalAt_const
#print axioms unimodalAt_zero_of_antitone
#print axioms unimodalAt_shift
#print axioms le_mode_of_le
#print axioms le_mode_of_ge
#print axioms mode_maximal
#print axioms logConcaveAt_of_geometric
#print axioms fall_persists
#print axioms perimeter_even
#print axioms perimeter_le
#print axioms perimeter_le_connected
#print axioms deficit_integral
#print axioms deficit_zero_iff
#print axioms deficit_mono
#print axioms gap_fill_count
#print axioms gap_zero_of_le
#print axioms vertex_count_even
#print axioms vertex_count_le
#print axioms scale_window
#print axioms deficit_h9_unimodal_chain
#print axioms deficit_h8_unimodal_chain
#print axioms gaps_h9_unimodal_chain
#print axioms gaps_h7_unimodal_chain
#print axioms chains_h11
#print axioms main_subcase

end BenzenoidDeficitSubcases
