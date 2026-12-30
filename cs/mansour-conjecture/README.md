# mansour-conjecture — non-progress subcases (entry 492)

Own explicit definitions, explicitly non-progress; Fourier
concentration of DNF formulas at a degree depending only on the
number of terms and the error (Mansour's conjecture) is untouched.
No concentration bound is given. Catalogue known: concentration at
degree `(t/ε)^{O(log log (t/ε) · log (1/ε))}` (Mansour 1995);
conjecture known for read-`k` DNFs with small `k`.

Assignments are `Fin n → Bool`; `chi S` is the sign character of a
coordinate set and `fhat f S` the average of `f * chi S`. Proved:
flipping a coordinate in `S` negates `chi S`
(`chi_flip_of_mem`), so flip-invariant functions have vanishing
coefficient (`fhat_eq_zero_of_invariant`); constants have no
nonempty coefficient; characters are orthonormal coefficient-wise
(`fhat_chi_self`, `fhat_chi_of_ne`); depending only on coordinates
`U` kills every coefficient not contained in `U`
(`fhat_eq_zero_of_dependsOn`), so a term of width `w` has no mass
above degree `w` (`fhat_termInd_eq_zero_of_card_lt`) and a DNF
avoiding a coordinate is flip-invariant there
(`dnfInd_flip_of_forall_not_mem`); tail mass is antitone in the
degree (`tail_antitone`), is exactly zero beyond `|U|` for
`U`-dependent functions (`tail_eq_zero_of_dependsOn`,
`concentrated_of_dependsOn`) and beyond `n` for every function
(`tail_eq_zero_card`); coefficients of a `[-1,1]`-valued function
are at most `1` (`fhat_abs_le_one`); `main_subcase`.

Side probes (not formalised, mansour97_search.py): exact Walsh
spectra of random `t`-term DNFs. Degree needed for tail mass at
most `0.01` averaged `4.83` (`n=12, t=4`, width 3, max 5), `5.80`
(`t=8`, max 6), `6.96` (`n=14, t=16`, width 3, max 7), `7.00`
(width 4, max 7), `6.42` (`n=16, t=32`, width 3, max 7; degree 0
already at error `0.1` as the formulas are almost always true) and
`8.00` (width 5, max 8), against `log2 (t/0.01)` from `8.64` to
`11.64`. Tribes needed degree `5`–`6` at error `0.01`; a single
term of width `5`/`8` concentrated at degree `4`/`3` despite exact
support degree `5`/`8`; OR concentrated at degree `0`–`3`. No
concentration bound and no counterexample were found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact PRs/issues in title (7 non-matching tokenised results
counted only, titles not printed), all-GitHub exact-ID 0,
exact-title 0, repositories 0 exact, code 20 hits path/repo only
(dossier/task/data/atlas mirrors, upstream `data/cs_lean.json`),
no `proofs/` path; non-duplicate, not crowded by exact search.
Nothing upstream.
