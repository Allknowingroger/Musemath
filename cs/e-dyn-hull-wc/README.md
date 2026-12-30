# e-dyn-hull-wc — non-progress subcases (entry 578)

Own explicit definitions, explicitly non-progress; the posed
question — a fully dynamic planar convex hull with worst-case
`O(log n)` update time (catalogue known: amortised `O(log n)`,
Brodal–Jacob 2002) — is untouched. No data structure, update
bound or lower bound is proved.

Proved: the hull contains its points (`subset_hull`), is
monotone (`hull_mono`) and convex (`hull_convex`), is
idempotent (`hull_hull`), empty/singleton hulls
(`hull_empty`, `hull_singleton`), inserting a point already in
the hull changes nothing (`hull_insert_of_mem`), insertion
only grows and deletion only shrinks the hull
(`hull_le_hull_insert`, `hull_diff_le`,
`hull_diff_of_not_mem`), extreme points of a hull lie among
the original points (`extreme_subset`) so a finite set has at
most as many hull vertices as points (`card_extreme_le`),
segments and midpoints of hull points stay in the hull
(`segment_subset_hull`, `midpoint_mem_hull`), a linear
functional on a nonempty finite set attains its maximum at a
point of the set (`exists_max_mem`), the hull of two points is
their segment (`hull_pair`), logarithmic scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims the main
result is an extremum invariant on unbalanced trees with no
worst-case bound stated — title only seen, disclosed, no body
read, nothing used (that invariant is not proved or used
here); all-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 10 hits, path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path. Verdict:
review-crowded at exact-ID level, no proof on main by path
metadata. A first exact-title query with the full punctuated
title failed validation and was rerun with an unpunctuated
title prefix. No bodies/code/diffs/handoffs read, nothing
copied. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for the
eighteen printed theorems.
