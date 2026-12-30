import Mathlib.Tactic

/-!
# e-3mfd-homeo-np — subcases (explicitly non-progress)

Stated problem (title): is homeomorphism of 3-manifolds in NP?
Catalogue known: elementary recursive (Kuperberg); NP for special
classes (lens spaces, elliptic).  Own explicit definitions below;
not claimed as a proof of the posed target.  No polynomial-size
certificate, Pachner-move length bound, normal-surface argument,
or hardness result is formalised; only elementary shadows:
f-vector/Euler relations for a closed triangulation, corner/edge
counting bounds, tetrahedron face/edge counts, Pachner-move
tetrahedron-count changes and their accumulation over a move
sequence, certificate-size and verification-cost arithmetic
(a polynomial-length, polynomially checkable certificate would
fit the NP shape), and encoding counts for face pairings.

Genuine attempt (side probe, homeo167_search.py, not formalised):
encoding a face pairing of `n` tetrahedra with gluing permutations
takes about 26.2 bits per tetrahedron at `n = 1000`, i.e. the
input size is `Theta(n log n)`; a Pachner certificate of `L`
moves takes about `L (2 + log2 (n + L))` bits, polynomial exactly
when `L` is.  Random face gluings identified almost all vertices
(mean vertex count about 1.02 at `n = 32`) with Euler
characteristic about `n`, far from closed-manifold triangulations.
No polynomial certificate bound and no obstruction was found.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only, returned no exact-ID or exact-title issue, no
repository, and code hits only at dossier/data/atlas mirror paths
(plus an own Musemath mention), no `proofs/` path.  No bodies
read, nothing used or copied.  Musemath-only regardless.
-/

namespace HomeoNp

/-- A tetrahedron has four triangular faces. -/
theorem tetra_faces : Nat.choose 4 3 = 4 := by decide

/-- A tetrahedron has six edges. -/
theorem tetra_edges : Nat.choose 4 2 = 6 := by decide

/-- Closed triangulation face count: `4T` face slots paired up
give `F = 2T` faces, from `4 * T = 2 * F`. -/
theorem faces_eq_two_mul {T F : ℕ} (h : 4 * T = 2 * F) : F = 2 * T := by
  omega

/-- Euler relation for a closed triangulated 3-manifold:
`V - E + F - T = 0` with `F = 2T` forces `E = V + T`. -/
theorem edges_eq_vertices_add_tets {V E F T : ℤ}
    (hchi : V - E + F - T = 0) (hF : F = 2 * T) : E = V + T := by
  omega

/-- Corner counting: if every identified vertex class contains
a corner and classes are disjoint, vertices number at most the
`4T` corners; in particular `V + T ≤ 5T`. -/
theorem vertices_add_tets_le {V T : ℕ} (h : V ≤ 4 * T) :
    V + T ≤ 5 * T := by omega

/-- Edge counting bound from the Euler relation: if `V ≤ 4T`
then `E = V + T ≤ 5T`. -/
theorem edges_le_five_mul {V E T : ℕ} (hE : E = V + T) (hV : V ≤ 4 * T) :
    E ≤ 5 * T := by omega

/-- Pachner move types, by tetrahedra before/after. -/
inductive Move where
  | m23 : Move
  | m32 : Move
  | m14 : Move
  | m41 : Move

/-- Change in tetrahedron count of a Pachner move. -/
def Move.delta : Move → ℤ
  | .m23 => 1
  | .m32 => -1
  | .m14 => 3
  | .m41 => -3

/-- Every Pachner move changes the tetrahedron count by at
most three in absolute value. -/
theorem Move.abs_delta_le (m : Move) : |m.delta| ≤ 3 := by
  cases m <;> simp [Move.delta]

/-- Total tetrahedron-count change of a move sequence. -/
def totalDelta (ms : List Move) : ℤ := (ms.map Move.delta).sum

/-- A sequence of `L` Pachner moves changes the tetrahedron
count by at most `3L` in absolute value: polynomially many moves
keep the triangulation polynomially sized. -/
theorem abs_totalDelta_le (ms : List Move) :
    |totalDelta ms| ≤ 3 * ms.length := by
  induction ms with
  | nil => simp [totalDelta]
  | cons m ms ih =>
      have h1 : |m.delta| ≤ 3 := m.abs_delta_le
      have h2 : totalDelta (m :: ms) = m.delta + totalDelta ms := by
        simp [totalDelta]
      rw [h2]
      calc |m.delta + totalDelta ms|
          ≤ |m.delta| + |totalDelta ms| := abs_add_le _ _
        _ ≤ 3 + 3 * ms.length := by
            have : (3 : ℤ) * (ms.length : ℤ) ≥ 0 := by positivity
            linarith [ih, h1]
        _ = 3 * (m :: ms).length := by simp; ring

/-- Euler characteristic is unchanged by the f-vector change of
a 2-3 Pachner move (`T+1, F+2, E+1`, `V` fixed) and of a 1-4
move (`T+3, F+6, E+4, V+1`), as integer arithmetic. -/
theorem euler_pachner (V E F T : ℤ) :
    V - (E + 1) + (F + 2) - (T + 1) = V - E + F - T ∧
    (V + 1) - (E + 4) + (F + 6) - (T + 3) = V - E + F - T := by
  constructor <;> ring

/-- Certificate size: a list of per-move bit counts each at
most `b` totals at most `length * b` bits. -/
theorem cert_bits_le (bits : List ℕ) (b : ℕ)
    (h : ∀ x ∈ bits, x ≤ b) : bits.sum ≤ bits.length * b := by
  induction bits with
  | nil => simp
  | cons x xs ih =>
      have hx : x ≤ b := h x (by simp)
      have hxs : xs.sum ≤ xs.length * b :=
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.sum_cons, List.length_cons]
      calc x + xs.sum ≤ b + xs.length * b := Nat.add_le_add hx hxs
        _ = (xs.length + 1) * b := by ring

/-- Polynomial certificate shadow: at most `n ^ 2` moves at at
most `n` bits each give at most `n ^ 3` certificate bits. -/
theorem cert_poly {L b n : ℕ} (hL : L ≤ n ^ 2) (hb : b ≤ n) :
    L * b ≤ n ^ 3 := by
  calc L * b ≤ n ^ 2 * n := Nat.mul_le_mul hL hb
    _ = n ^ 3 := by ring

/-- Verification-cost shadow: checking `L ≤ n` moves at cost at
most `c * (n + L)` each costs at most `2 * c * n ^ 2` in total,
polynomial in the input size. -/
theorem verify_poly {L c n : ℕ} (hL : L ≤ n) :
    L * (c * (n + L)) ≤ 2 * c * n ^ 2 := by
  have h1 : n + L ≤ 2 * n := by omega
  calc L * (c * (n + L)) ≤ n * (c * (2 * n)) :=
        Nat.mul_le_mul hL (Nat.mul_le_mul_left c h1)
    _ = 2 * c * n ^ 2 := by ring

/-- Face-pairing encodings are counted among all functions on
`4n` face slots: there are `(4n) ^ (4n)` of those. -/
theorem card_face_functions (n : ℕ) :
    Fintype.card (Fin (4 * n) → Fin (4 * n)) = (4 * n) ^ (4 * n) := by
  simp

/-- NP-shape shadow: if a yes-instance has a certificate of
length at most `p` accepted by a checker, then the bounded
existential statement over certificates holds.  The content of
the posed problem is producing such a polynomial `p` and
checker for homeomorphism; neither is given here. -/
theorem exists_cert_of_accepted {Cert : Type*} (check : Cert → Bool)
    (len : Cert → ℕ) (p : ℕ) (c : Cert) (hcheck : check c = true)
    (hlen : len c ≤ p) :
    ∃ c' : Cert, len c' ≤ p ∧ check c' = true :=
  ⟨c, hlen, hcheck⟩

/-- Homeomorphism as an equivalence relation, shadow: any
reflexive, symmetric, transitive relation identifies each object
with itself and transports identifications. -/
theorem equiv_shadow {α : Type*} (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (hsymm : ∀ {a b}, R a b → R b a)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) {a b : α}
    (h : R a b) : R a a ∧ R b a ∧ R a b :=
  ⟨hrefl a, hsymm h, htrans h (hrefl b)⟩

/-- Scale arithmetic: a quadratic certificate bound is below a
cubic one once `n ≥ 1`, and both are dwarfed by the elementary
recursive scale in the catalogue. -/
theorem scale_window {n : ℕ} (hn : 1 ≤ n) : n ^ 2 ≤ n ^ 3 := by
  apply Nat.pow_le_pow_right hn
  norm_num

/-- Main subcase conjunction. -/
theorem main_subcase {V E F T : ℤ} (hchi : V - E + F - T = 0)
    (hF : F = 2 * T) (ms : List Move) :
    E = V + T ∧ |totalDelta ms| ≤ 3 * ms.length ∧
    Nat.choose 4 3 = 4 ∧ Nat.choose 4 2 = 6 :=
  ⟨edges_eq_vertices_add_tets hchi hF, abs_totalDelta_le ms,
   tetra_faces, tetra_edges⟩

#print axioms tetra_faces
#print axioms faces_eq_two_mul
#print axioms edges_eq_vertices_add_tets
#print axioms edges_le_five_mul
#print axioms Move.abs_delta_le
#print axioms abs_totalDelta_le
#print axioms euler_pachner
#print axioms cert_poly
#print axioms verify_poly
#print axioms card_face_functions
#print axioms exists_cert_of_accepted
#print axioms equiv_shadow
#print axioms scale_window
#print axioms main_subcase

end HomeoNp
