# splay-split-conjecture — non-progress subcases (entry 561)

Own explicit definitions, explicitly non-progress; the posed
question — can a splay tree be cut completely apart in linear
time, catalogue known open, proved up to an `O(log log n)`
factor and `O(n alpha(n))` when the first tree is a path — is
untouched.  No linear split bound, superlinear family, or
potential argument is given.

Proved: cutting every node apart yields exactly `size` pieces
(`pieces_eq_size`), with inorder length equal to size
(`inorder_length`); a root split partitions size and key
sequence into left subtree, root and right subtree
(`size_node`, `inorder_node`, `root_mem_inorder`), both sides
strictly smaller (`size_left_lt`, `size_right_lt`) and one side
holding at least half the non-root keys
(`exists_side_ge_half`); height at most size and size below
`2 ^ height` (`height_le_size`, `size_lt_two_pow_height`);
rotations preserve inorder and size (`inorder_rotateRight`,
`inorder_rotateLeft`, `size_rotateRight`, `size_rotateLeft`);
a per-cut depth cap bounds total cutting cost
(`cutCost_le_of_forall_le`), linearly from a constant cap
(`cutCost_linear_of_const_cap`) and only quadratically from the
trivial cap (`cutCost_quadratic_of_trivial_cap`), with
frozen-cost permutation invariance (`cutCost_perm`); log-log
scale arithmetic (`log2_log2_le`, `log2_log2_unbounded`);
`main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims the linear split
bound was proved in Lean in a public library — title only seen,
disclosed, no body read, nothing used; all-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 10 hits, path/repo
only (upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path.  Verdict: review-crowded at exact-ID level, no
proof on main by path metadata.  No bodies/code/diffs/handoffs
read, nothing copied or used.  Musemath-only regardless.  Nothing
upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the ten printed
theorems.
