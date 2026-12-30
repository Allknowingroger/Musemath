# tcs500-7265-deterministic-polynomial-time-constructi — non-progress subcases (entry 484)

Own explicit definitions, explicitly non-progress; whether a
deterministic polynomial-time algorithm outputs a prime of any
given bit length `n` is untouched. No algorithm and no running-time
bound is given.

Bit length is defined here as `2 ^ (n - 1) ≤ p < 2 ^ n`. Proved:
`2 ^ n` is not prime for `n ≥ 2`; a prime of every bit length
`n ≥ 2` exists (Bertrand's postulate at `2 ^ (n - 1)`, the endpoint
`2 ^ n` excluded since it is composite); no prime has bit length
`1`; bit length is unique; the search interval
`[2 ^ (n - 1), 2 ^ n)` contains exactly `2 ^ (n - 1)` candidates,
so testing every candidate is exponential in `n` without a far
stronger prime-gap bound than is known; a least prime of each bit
length `n ≥ 2` exists; Euclid's argument gives a prime exceeding
any `n` (a prime divisor of `n ! + 1`), with no bit-length control;
and every `n ! + k` with `2 ≤ k ≤ n` is composite, giving runs of
`n - 1` consecutive composites.

Side probes (not formalised, prime89_search.py): exact sieve to
`10 ^ 7` — maximal prime gap 154 (after 4652353), 72 below `10 ^ 5`,
114 below `10 ^ 6`; odd candidates tested from `2 ^ (n - 1) + 1`
up to the first prime for bit lengths `n = 4..128` and
160/192/224/256/384/512 (Miller–Rabin with the first 16 prime
bases, a probe not a proof for large `n`) — worst 226 odd
candidates tested at `n = 121`, 185 at `n = 384`, 150 at `n = 160`,
consistent with the heuristic expectation of about
`(n - 1) ln 2 / 2` odd trials, but no polylogarithmic prime-gap
bound and no deterministic polynomial-time construction follows;
smallest prime factors of Euclid numbers `n ! + 1` for `n ≤ 12`
(e.g. `11 ! + 1` is itself prime, `12 ! + 1` has factor 13), so
Euclid numbers give no bit-length control. No construction and
no lower bound found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs89.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for nine printed
theorems and [propext, Quot.sound] for factorial_add_not_prime.
Early runs proof-script errors only (divisor-lemma direction,
unfolding bit length for omega, factorial notation, deprecated
push_neg, Nat.dvd_sub form), fixed with no statement change,
those runs' sorryAx not claimed; lake by elan path. No
handoffs/reviews/proof/PR bodies read or used, nothing
inadvertently seen beyond the disclosed GitHub titles.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 9 hits path/repo only (dossier/data/catalogue/atlas
mirrors, upstream data/cs_lean.json, no proofs/ path).
Disclosure: the upstream-scoped tokenised search returned 3
unrelated review-issue titles, seen, no bodies read. Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless, nothing upstream.
