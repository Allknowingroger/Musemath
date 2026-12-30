import Mathlib.Tactic

/-!
Non-progress subcases for `fcc-clusters-have-most-contacts-large-n`
(Left to Solve chemistry iteration 18, entry 608).

Own explicit definitions: the fcc lattice is the set of integer
triples with even coordinate sum, with the twelve neighbour steps
that are the permutations of `(±1, ±1, 0)`; a cluster shadow is a
degree function `d` on `n` spheres with handshake identity
`∑ d = 2 * c` for `c` contacts and every degree at most `12`
(the kissing bound, assumed here, not proved), and the deficit is
`6 * n - c`.  This does **not** claim the posed problem (whether
for all large `n` the most contacts among `n` equal spheres are
attained by a subset of the fcc crystal; catalogue metadata:
`c_A(n) = 6n - (1+o(1)) * 6 * 2^(1/3) * n^(2/3)`, the fcc deficit
coefficient is about `7.559`, while for unrestricted packings only
a deficit above `0.926 * n^(2/3)` is known), which is untouched.
-/

namespace FccClusterSubcases

/-- The twelve fcc neighbour steps: permutations of `(±1, ±1, 0)`. -/
def neighbours : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
   (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]

theorem neighbour_count : neighbours.length = 12 := by decide

theorem neighbours_nodup : neighbours.Nodup := by decide

theorem neighbour_norm_sq :
    neighbours.all (fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 == 2) = true := by
  decide

theorem neighbour_one_zero :
    neighbours.all (fun v =>
      [v.1, v.2.1, v.2.2].count 0 == 1) = true := by
  decide

theorem neighbour_coords :
    neighbours.all (fun v =>
      (v.1 == -1 || v.1 == 0 || v.1 == 1)
        && (v.2.1 == -1 || v.2.1 == 0 || v.2.1 == 1)
        && (v.2.2 == -1 || v.2.2 == 0 || v.2.2 == 1)) = true := by
  decide

theorem neighbour_neg_mem :
    neighbours.all (fun v => (-v.1, -v.2.1, -v.2.2) ∈ neighbours) = true := by
  decide

theorem neighbour_sum :
    neighbours.all (fun v =>
      v.1 + v.2.1 + v.2.2 == -2 || v.1 + v.2.1 + v.2.2 == 0
        || v.1 + v.2.1 + v.2.2 == 2) = true := by
  decide

/-- A neighbour step preserves the even-sum (fcc) parity. -/
theorem neighbour_preserves_parity (p v : ℤ × ℤ × ℤ)
    (hp : Even (p.1 + p.2.1 + p.2.2)) (hv : v ∈ neighbours) :
    Even ((p.1 + v.1) + (p.2.1 + v.2.1) + (p.2.2 + v.2.2)) := by
  have hstep : Even (v.1 + v.2.1 + v.2.2) := by
    simp only [neighbours, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl <;> decide
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hstep
  exact ⟨a + b, by omega⟩

/-- No even-sum integer vector has squared norm `1`: the squared
norm has the same parity as the coordinate sum. -/
theorem norm_sq_ne_one_of_even_sum (v : ℤ × ℤ × ℤ)
    (h : Even (v.1 + v.2.1 + v.2.2)) :
    v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≠ 1 := by
  obtain ⟨k, hk⟩ := h
  have heven : Even (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
    refine ⟨2 * k ^ 2 - (v.1 * v.2.1 + v.2.1 * v.2.2 + v.2.2 * v.1), ?_⟩
    have hid : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
        = (v.1 + v.2.1 + v.2.2) ^ 2
          - 2 * (v.1 * v.2.1 + v.2.1 * v.2.2 + v.2.2 * v.1) := by ring
    rw [hid, hk]; ring
  obtain ⟨m, hm⟩ := heven
  omega

/-- Cluster shadow: `n` spheres, `c` contacts, degrees `d`. -/
structure Cluster where
  n : ℕ
  c : ℕ
  d : Fin n → ℕ
  handshake : ∑ i, d i = 2 * c
  degree_le : ∀ i, d i ≤ 12

/-- The contact deficit `6n - c`. -/
def deficit (cl : Cluster) : ℤ := 6 * cl.n - cl.c

theorem contacts_le (cl : Cluster) : cl.c ≤ 6 * cl.n := by
  have h : ∑ i, cl.d i ≤ ∑ _i : Fin cl.n, 12 :=
    Finset.sum_le_sum fun i _ => cl.degree_le i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [cl.handshake] at h
  omega

theorem deficit_nonneg (cl : Cluster) : 0 ≤ deficit cl := by
  have := contacts_le cl
  unfold deficit
  omega

/-- Twice the deficit is the total missing degree below `12`. -/
theorem twice_deficit (cl : Cluster) :
    2 * deficit cl = ∑ i, (12 - (cl.d i : ℤ)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (∑ i, (cl.d i : ℤ)) = 2 * cl.c := by
    exact_mod_cast cl.handshake
  rw [h]
  unfold deficit
  ring

theorem average_degree_le (cl : Cluster) (hn : 0 < cl.n) :
    2 * (cl.c : ℝ) / cl.n ≤ 12 := by
  have h := contacts_le cl
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < cl.n)]
  have h' : (cl.c : ℝ) ≤ 6 * cl.n := by exact_mod_cast h
  linarith

/-- General degree bound: degrees at most `K` give `2c ≤ K * n`
(for simple cubic `K = 6`, bcc `K = 8`, fcc/hcp `K = 12`). -/
theorem contacts_le_of_degree_le {n c K : ℕ} {d : Fin n → ℕ}
    (handshake : ∑ i, d i = 2 * c) (hd : ∀ i, d i ≤ K) :
    2 * c ≤ K * n := by
  have h : ∑ i, d i ≤ ∑ _i : Fin n, K :=
    Finset.sum_le_sum fun i _ => hd i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, handshake] at h
  rw [mul_comm K n]
  exact h

theorem simple_cubic_contacts_le {n c : ℕ} {d : Fin n → ℕ}
    (handshake : ∑ i, d i = 2 * c) (hd : ∀ i, d i ≤ 6) :
    c ≤ 3 * n := by
  have := contacts_le_of_degree_le handshake hd
  omega

theorem bcc_contacts_le {n c : ℕ} {d : Fin n → ℕ}
    (handshake : ∑ i, d i = 2 * c) (hd : ∀ i, d i ≤ 8) :
    c ≤ 4 * n := by
  have := contacts_le_of_degree_le handshake hd
  omega

/-- With no interior sphere (every degree at most `11`),
`2c ≤ 11n`. -/
theorem no_interior_contacts_le {n c : ℕ} {d : Fin n → ℕ}
    (handshake : ∑ i, d i = 2 * c) (hd : ∀ i, d i ≤ 11) :
    2 * c ≤ 11 * n :=
  contacts_le_of_degree_le handshake hd

/-- Adding one sphere making `k` new contacts changes the deficit
by exactly `6 - k`. -/
theorem deficit_add (n c k : ℤ) :
    6 * (n + 1) - (c + k) = (6 * n - c) + (6 - k) := by ring

theorem deficit_add_interior (n c : ℤ) :
    6 * (n + 1) - (c + 12) = (6 * n - c) - 6 := by ring

theorem deficit_add_six (n c : ℤ) :
    6 * (n + 1) - (c + 6) = 6 * n - c := by ring

theorem deficit_add_surface (n c k : ℤ) (hk : k < 6) :
    6 * n - c < 6 * (n + 1) - (c + k) := by
  rw [deficit_add]; linarith

/-- The fcc deficit is at least the unrestricted deficit, with
equality exactly when fcc attains the unrestricted optimum. -/
theorem deficit_antitone_contacts (n cA c : ℤ) (h : cA ≤ c) :
    6 * n - c ≤ 6 * n - cA := by linarith

theorem deficit_eq_iff (n cA c : ℤ) :
    6 * n - cA = 6 * n - c ↔ cA = c := by constructor <;> intro h <;> linarith

/-- The catalogue fcc deficit coefficient `6 * 2^(1/3)` lies
between `7.554` and `7.56`. -/
theorem cube_root_two_bounds {t : ℝ} (ht : 0 < t) (h : t ^ 3 = 2) :
    1.259 < t ∧ t < 1.26 := by
  constructor
  · by_contra hc
    push Not at hc
    have : t ^ 3 ≤ 1.259 ^ 3 :=
      pow_le_pow_left₀ ht.le hc 3
    rw [h] at this
    norm_num at this
  · by_contra hc
    push Not at hc
    have : 1.26 ^ 3 ≤ t ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hc 3
    rw [h] at this
    norm_num at this

theorem fcc_coefficient_bounds {t : ℝ} (ht : 0 < t) (h : t ^ 3 = 2) :
    7.554 < 6 * t ∧ 6 * t < 7.56 := by
  obtain ⟨h1, h2⟩ := cube_root_two_bounds ht h
  constructor <;> linarith

/-- Catalogue coefficient comparisons: the unrestricted deficit
coefficient `0.926` is far below the fcc one, and the stated fcc
upper-bound coefficient `5.345` also lies below it. -/
theorem coefficient_window :
    (926 / 1000 : ℝ) < 5345 / 1000 ∧ (5345 / 1000 : ℝ) < 7554 / 1000
      ∧ (66 / 10 : ℝ) < 7554 / 1000 - 926 / 1000
      ∧ (22 / 10 : ℝ) < 756 / 100 - 5345 / 1000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- A deficit lower bound `D ≥ a * s` is a contacts upper bound. -/
theorem contacts_of_deficit_ge {n c a s : ℝ}
    (h : a * s ≤ 6 * n - c) : c ≤ 6 * n - a * s := by linarith

/-- The golden ratio, for the icosahedral comparison: the
icosahedron's circumradius over edge length is below `1`, so a
central sphere and all twelve shell spheres cannot pairwise touch
exactly. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_bounds : 1.61 < phi ∧ phi < 1.62 := by
  have h1 : Real.sqrt 5 < 2.24 := by
    rw [show (2.24 : ℝ) = Real.sqrt (2.24 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num
  have h2 : 2.23 < Real.sqrt 5 := by
    rw [show (2.23 : ℝ) = Real.sqrt (2.23 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num
  unfold phi
  constructor <;> linarith

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  rw [div_pow, add_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ring

theorem icosa_radius_sq_lt : 1 + phi ^ 2 < 4 := by
  rw [phi_sq]
  have := phi_bounds.2
  linarith

/-- Exact small fcc shapes from the search (cuboctahedral shells
`n = 13, 55, 147` and the octahedral `n = 19` shape) and the
heuristic fcc-versus-hcp contact counts at `n = 38, 55, 147`.
These are search values, not claimed optimal. -/
theorem scale_window :
    6 * 13 - 36 = 42 ∧ 6 * 19 - 60 = 54 ∧ 6 * 55 - 216 = 114
      ∧ 6 * 147 - 660 = 222 ∧ 141 < 144 ∧ 218 < 220
      ∧ 664 < 667 ∧ (42 : ℝ) / 13 < 3.24 := by
  norm_num

theorem main_subcase :
    neighbours.length = 12
      ∧ (∀ cl : Cluster, cl.c ≤ 6 * cl.n)
      ∧ (∀ n c : ℤ, 6 * (n + 1) - (c + 6) = 6 * n - c)
      ∧ 1 + phi ^ 2 < 4 := by
  exact ⟨neighbour_count, contacts_le, deficit_add_six,
    icosa_radius_sq_lt⟩

#print axioms neighbour_count
#print axioms neighbours_nodup
#print axioms neighbour_norm_sq
#print axioms neighbour_one_zero
#print axioms neighbour_coords
#print axioms neighbour_neg_mem
#print axioms neighbour_sum
#print axioms neighbour_preserves_parity
#print axioms norm_sq_ne_one_of_even_sum
#print axioms contacts_le
#print axioms deficit_nonneg
#print axioms twice_deficit
#print axioms average_degree_le
#print axioms contacts_le_of_degree_le
#print axioms simple_cubic_contacts_le
#print axioms bcc_contacts_le
#print axioms no_interior_contacts_le
#print axioms deficit_add
#print axioms deficit_add_interior
#print axioms deficit_add_six
#print axioms deficit_add_surface
#print axioms deficit_antitone_contacts
#print axioms deficit_eq_iff
#print axioms cube_root_two_bounds
#print axioms fcc_coefficient_bounds
#print axioms coefficient_window
#print axioms contacts_of_deficit_ge
#print axioms phi_bounds
#print axioms phi_sq
#print axioms icosa_radius_sq_lt
#print axioms scale_window
#print axioms main_subcase

end FccClusterSubcases
