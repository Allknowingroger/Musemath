# Chvátal–Sankoff constant γ₄ — certified enclosure, explicitly non-progress

Claimed interval: **[589413364681/1099511627776, 773/1000]**
≈ [0.5360683323, 0.773], an exact enclosure of
γ₄ = lim E[LCS(Xₙ, Yₙ)]/n for uniform strings over a 4-letter alphabet.

**This is not progress.** The brief records claimed rigorous bounds
0.625620068 ≤ γ₄ ≤ 0.678862 (2026 computer-assisted certificates, not yet
refereed) and unflagged bounds 0.614333 ≤ γ₄ ≤ 0.708236. Both ends of the
present enclosure are far weaker; it improves neither end and is labelled
non-progress throughout. It is an independently computed, exactly verified
enclosure only. Duplicate-disclosed: 6 open PRs on this problem
(#234, #401, #412, #431, #573, #1083) may already certify far stronger
bounds; handoff/review bodies were not read or used, no upstream code was
read or copied, and no Builds-on credit is claimed.

## Lower bound: γ₄ ≥ E[L₁₁]/11, computed exactly

By superadditivity (splitting both strings into blocks, the LCS of the
concatenations is at least the sum of the block LCS lengths),
E[L_{m+n}] ≥ E[L_m] + E[L_n], so γ₄ = supₙ E[Lₙ]/n as stated in the
brief, and γ₄ ≥ E[L₁₁]/11 for the specific value computed here.

`run.py` computes E[L₁₁] exactly, with no floating-point approximation
in the result:

- For fixed X of length 11, Y is built one letter at a time. The state
  is the LCS profile S = {s₁ < … < s_L}, where s_k is the least i with
  LCS(X[:i], Y) = k; then L = |S| = LCS(X, Y). Appending a letter c to
  Y updates s'_k = min(s_k, first position of c in X strictly after
  s_{k−1}) (s₀ = 0), with s'_{L+1} the first position of c after s_L if
  one exists. Justification: a common subsequence of length k between
  X[:i] and Y+c either avoids the new letter, or ends with it, in which
  case its first k−1 letters form a common subsequence between Y and a
  prefix of X ending before an occurrence of c, and the earliest such
  prefix ends at s_{k−1}. `run.py` asserts this transition rule against
  direct LCS dynamic programming for every X ∈ {0,1,2,3}⁴, every
  Y ∈ {0,1,2,3}³ and every appended letter.
- Y strings are counted by profile with a deterministic-transition DP
  over the 2¹¹ subsets S. X ranges over the 175275 representatives of
  {0,1,2,3}¹¹ under alphabet permutation (canonical first-occurrence
  form), weighted by orbit size 4!/(4−u)! for u distinct letters; LCS is
  invariant under relabelling, so each of the 4²² pairs (X, Y) is
  counted exactly once — `run.py` asserts the total pair count.
- The DP is NumPy-vectorised in chunks of representatives. Every count
  is an integer (per-representative Y-counts ≤ 4¹¹; weighted chunk sums
  < 2⁵³), so float64 arithmetic on them is exact integer arithmetic;
  integrality is asserted per chunk before exact integer accumulation.
- Cross-check: the same machinery at n = 4 is asserted against
  brute-force enumeration of all 4⁸ pairs.

Result: E[L₁₁] = 6483547011491/1099511627776 ≈ 5.8967516556, hence
γ₄ ≥ E[L₁₁]/11 = 589413364681/1099511627776 ≈ 0.5360683323.
(The exact ratios E[Lₙ]/n increase through n = 11 in scratch
computation — 0.48954, 0.50267, 0.51330, 0.52214, 0.52962, 0.53607 for
n = 6…11 — consistent with convergence from below to γ₄ ≈ 0.654; only
n = 11 is claimed. No simulation or heuristic value is used anywhere.)

## Upper bound: γ₄ ≤ 773/1000 by the first-moment method

For any k, if Lₙ ≥ k there is at least one pair of index sets
I, J ⊆ {1,…,n} of size k with X_I = Y_J (as strings). The expected
number of such pairs is C(n,k)² · 4^{−k}: there are C(n,k)² pairs
(I, J), and for each, P(X_I = Y_J) = Σ_s P(X_I = s)P(Y_J = s)
= 4^k · 4^{−2k} = 4^{−k}. By Markov's inequality (first moment),
P(Lₙ ≥ k) ≤ C(n,k)² 4^{−k}.

Also C(n,k) ≤ 2^{n·H₂(k/n)}, where H₂ is binary entropy: from
1 = (p + (1−p))ⁿ ≥ C(n,k) p^k (1−p)^{n−k} with p = k/n.

Take a = 773/1000 and k = ⌈an⌉. Then
log₂ P(Lₙ ≥ k) ≤ n·(2H₂(k/n) − 2k/n), and the bracket tends to
2H₂(a) − 2a < 0 because H₂(a) < a. That inequality is verified in
`run.py` in exact integer arithmetic:
H₂(773/1000) < 773/1000
⟺ −(773/1000)log₂(773/1000) − (227/1000)log₂(227/1000) < 773/1000
⟺ 773·log₂(1000/773) + 227·log₂(1000/227) < 773
⟺ 1000¹⁰⁰⁰ < 2⁷⁷³ · 773⁷⁷³ · 227²²⁷, which holds.

So P(Lₙ ≥ ⌈an⌉) decays exponentially in n. Since Lₙ ≤ n,
E[Lₙ] ≤ ⌈an⌉ + n·P(Lₙ > ⌈an⌉), and dividing by n and letting
n → ∞ gives γ₄ ≤ a = 773/1000. (This is the classical
Chvátal–Sankoff first-moment bound, whose optimal constant from this
method is ≈ 0.7729; 773/1000 is a rational just above it. It does not
approach the brief's recorded upper bounds.)

## Error analysis

There is no numerical error to budget: the lower endpoint is an exact
rational obtained by exact integer counting (with the float64-exactness
argument and assertions above), the upper endpoint is an exact rational
whose key inequality is checked with exact big integers, and the two
limit arguments (superadditivity below, exponential first-moment decay
above) are proved in the text above. The only cited facts are the
brief's own statements that γ₄ = supₙ E[Lₙ]/n exists and the recorded
bounds used solely for the non-progress disclosure. `run.py` uses only
the standard library plus NumPy, no network, and runs in about two
minutes on one core.

## What is not claimed

No improvement on either recorded bound, no determination of γ₄, and no
claim about the exact value of E[Lₙ]/n for n > 11. The interval is an
enclosure of γ₄ only, certified as described, explicitly non-progress.
