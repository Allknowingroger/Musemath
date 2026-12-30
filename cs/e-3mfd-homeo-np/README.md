# e-3mfd-homeo-np — non-progress subcases (entry 562)

Own explicit definitions, explicitly non-progress; the posed
question — is homeomorphism of 3-manifolds in NP, catalogue known
elementary recursive (Kuperberg) and NP for special classes (lens
spaces, elliptic) — is untouched.  No polynomial-size
certificate, Pachner-move length bound, normal-surface argument,
or hardness result is given.

Proved: a tetrahedron has four faces and six edges
(`tetra_faces`, `tetra_edges`); closed-triangulation face count
`F = 2T` from `4T = 2F` (`faces_eq_two_mul`); Euler relation
`E = V + T` from `V - E + F - T = 0` and `F = 2T`
(`edges_eq_vertices_add_tets`), with `E ≤ 5T` when `V ≤ 4T`
(`edges_le_five_mul`, `vertices_add_tets_le`); Pachner moves
change the tetrahedron count by at most three
(`Move.abs_delta_le`), so `L` moves change it by at most `3L`
(`abs_totalDelta_le`), and the 2-3 / 1-4 f-vector changes
preserve Euler characteristic (`euler_pachner`);
certificate-size arithmetic (`cert_bits_le`, `cert_poly`: at most
`n ^ 2` moves at at most `n` bits each give at most `n ^ 3`
bits) and verification-cost arithmetic (`verify_poly`: checking
`L ≤ n` moves at cost at most `c * (n + L)` each costs at most
`2 * c * n ^ 2`); face-pairing encodings counted among
`(4n) ^ (4n)` functions on face slots (`card_face_functions`);
NP-shape and equivalence-relation shadows
(`exists_cert_of_accepted`, `equiv_shadow`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 10 hits, path/repo only (dossier/data/atlas
mirrors and an own Musemath mention), no `proofs/` path.
Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata.  No bodies/code/diffs/handoffs read,
nothing copied or used.  Musemath-only regardless.  Nothing
upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none, [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the fourteen printed
theorems.
