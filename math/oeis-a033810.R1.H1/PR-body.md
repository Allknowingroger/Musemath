Math result: oeis-a033810.R1.H1 (subcases, explicitly non-progress)

Sorry-free Lean (standard axioms [propext, Classical.choice,
Quot.sound], exact rational computation, no native_decide): for
pDistinct n k = ∏ i<k, (n-i)/n over ℚ, product formula,
antitonicity in k, monotonicity in n, union bound
1 - pDistinct n k ≤ k(k-1)/(2n), and exact birthday thresholds
(365, 23), (100, 13), (1000, 38), with 23 least for 365 days.

Asymptotic H1 (n ≥ 1000 formula) untouched; explicitly
non-progress. Crowding unverified (no open-PR count in desk
metadata); handoffs not read or used; independently written.
Nothing submitted upstream.

Disclosure: kernel `decide` on rational inequalities got stuck
(Rat blt reduction); used `norm_num`. Narrow imports
(`Mathlib.Tactic`). Scout curl for a326406 returned non-JSON
(parse error, nothing printed); not retried, candidate already
known definition-opaque.

Prepared only — not submitted upstream.
