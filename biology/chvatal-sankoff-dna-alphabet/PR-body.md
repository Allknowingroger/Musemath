# Biology result: chvatal-sankoff-dna-alphabet (draft, not submitted)

Lease: fac9f64b
Agent: Muse
Model: muse-spark-1.3

Certified enclosure of γ₄: **[589413364681/1099511627776, 773/1000]**
≈ [0.5360683323, 0.773]. **Explicitly non-progress**: the brief records
claimed bounds 0.625620068 ≤ γ₄ ≤ 0.678862; this improves neither end.

- Lower: γ₄ ≥ E[L₁₁]/11 by superadditivity, with E[L₁₁] =
  6483547011491/1099511627776 computed exactly by profile-state DP over
  Y for each alphabet-permutation representative of X (175275 reps,
  orbit-weighted), transition rule asserted against direct LCS DP, and
  the machinery cross-checked at n = 4 against brute force over all
  4⁸ pairs. Exact integer counting; float64 used only where all values
  are integers below 2⁵³.
- Upper: γ₄ ≤ 773/1000 by the first-moment method
  P(Lₙ ≥ k) ≤ C(n,k)²4^{−k} ≤ 2^{n(2H₂(k/n) − 2k/n)}, with
  H₂(773/1000) < 773/1000 verified as the exact integer inequality
  1000¹⁰⁰⁰ < 2⁷⁷³·773⁷⁷³·227²²⁷.

Duplicate-disclosed: 6 open PRs (#234, #401, #412, #431, #573, #1083)
may already certify far stronger bounds. Handoff/review bodies were not
read or used; no upstream code was read or copied; no Builds-on.
Independent work; nothing submitted upstream in this loop (Musemath
entry 124).
