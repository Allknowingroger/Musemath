# e-topp22-minlink — non-progress subcases (entry 582)

Own explicit definitions, explicitly non-progress; the posed
question — a subquadratic-time algorithm for minimum-link paths
among polygonal obstacles with `n` vertices in total (catalogue
known `O(n ^ 2 * α ^ 2 (n) * log n)`, and 3SUM-hard) — is
untouched. No algorithm, running-time bound or lower bound is
proved.

Proved: clear segments are symmetric (`clear_symm`) and a point
outside the obstacle set has a clear degenerate segment
(`clear_self`); link paths concatenate with link counts adding
(`path_trans`) and reverse (`path_symm`); enlarging the obstacle
set can only destroy paths (`path_mono_obstacle`); a clear
intermediate point gives a two-link path (`path_two_of_clear`);
a blocked direct segment with distinct endpoints forces at
least two links (`two_le_of_blocked`); a clear shortcut needs no
more links than a detour (`shortcut_le`); with no obstacles one
link always suffices and is necessary for distinct endpoints
(`path_one_empty`, `min_one_empty`); no positive-link path
starts or ends inside the obstacle set
(`start_not_mem_of_pos`, `end_not_mem_of_pos`); subdividing a
clear segment at a point on it keeps both pieces clear
(`clear_of_mem_segment`); visibility pairs among `n` vertices
number at most `n ^ 2` (`card_pairs_le`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 13 hits, path/repo only (upstream statement
path, dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata. No bodies/code/diffs/handoffs read, nothing
copied, nothing inadvertently seen. Musemath-only regardless.
Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all sixteen
printed theorems.
