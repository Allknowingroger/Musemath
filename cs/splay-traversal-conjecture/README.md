# splay-traversal-conjecture — non-progress subcases (entry 560)

Own explicit definitions, explicitly non-progress; the posed
question — whether visiting a splay tree in the order of another
tree is always cheap, catalogue known open with `O(n log n)` in
general and linear in special cases — is untouched.  No linear
traversal bound, superlinear family, or potential argument is
given.

Proved: preorder and inorder traversals are permutations of the
same keys (`preorder_perm_inorder`, `mem_preorder_iff`,
`preorder_nodup_of_inorder_nodup`), with lengths equal to tree
size (`inorder_length`, `preorder_length`); the first preorder
key is the root (`preorder_head_node`); rotations preserve
inorder, size, and the traversal key multiset
(`inorder_rotateRight`, `inorder_rotateLeft`, `size_rotateRight`,
`size_rotateLeft`, `preorder_rotateRight_perm`); a per-access
depth cap `D` bounds total traversal cost by `size * D`
(`traversalCost_le_of_forall_le`, `preorder_traversalCost_le`),
so the trivial cap `size - 1` gives only a quadratic bound
(`preorder_traversalCost_quadratic`); root-first and frozen-cost
permutation shadows (`traversalCost_root_first`,
`traversalCost_perm`); scale arithmetic
(`four_mul_le_mul_log2`, `depth_cap_unbounded`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream exact-ID
1 open review issue whose title claims the same theorem was proved
in Lean in a public library — title only seen, disclosed, no body
read, nothing used; all-GitHub exact-ID 0, exact-title 0,
repositories 0 exact; code search 10 hits, path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path.  Verdict: review-crowded at exact-ID level, no
proof on main by path metadata.  No bodies/code/diffs/handoffs
read, nothing copied or used.  Musemath-only regardless.  Nothing
upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] or [propext, Quot.sound] for the ten printed theorems.
