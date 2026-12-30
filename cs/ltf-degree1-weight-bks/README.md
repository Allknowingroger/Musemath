# ltf-degree1-weight-bks — non-progress subcases (entry 558)

Own explicit definitions, explicitly non-progress; the posed
question — the Benjamini–Kalai–Schramm conjecture that every
linear threshold function has Fourier weight `W^{≤1} ≥ 2/π`,
catalogue known `W^{≤1} ≥ 0.55100929` — is untouched. No
general lower bound is given. Here `W^{≤1}` includes the
degree-zero term: `(avg f)^2 + ∑ i, (hat f i)^2`.

Proved: coordinate characters are orthogonal over the cube
(`sum_chi`, `sum_chi_mul`, `avg_chi_mul`); dictators have
`W^{≤1} = 1` (`Wle1_dictator`), constants have `W^{≤1} = c^2`
(`Wle1_const`), and negation preserves `W^{≤1}`
(`Wle1_neg`); threshold representations are invariant under
positive scaling (`isLTF_smul`); the two-variable AND is a
linear threshold function with `W^{≤1} = 3/4` (`isLTF_and2`,
`Wle1_and2`); a dominant positive weight forces a dictator,
hence `W^{≤1} = 1` (`eq_dictator_of_dominant`,
`Wle1_eq_one_of_dominant`); weighted degree-one coefficients
recover the average of `f` times the linear form
(`sum_weight_hat`), giving `theta * avg f ≤ ∑ i, w i * hat f i`
(`theta_mul_avg_le`); each weight has the same sign as the
corresponding degree-one Fourier coefficient
(`mul_hat_nonneg`); and Bessel's inequality gives
`W^{≤1} ≤ 1` for `±1`-valued functions (`Wle1_le_one`);
`main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 14 hits, path/repo only (upstream statement and
reductions paths, dossier/data/atlas mirrors, and an external
repository's README/bib paths), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main
by path metadata. No bodies/code/diffs/handoffs read, nothing
copied or used. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all fifteen printed theorems.
