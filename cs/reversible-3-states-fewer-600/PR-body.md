# reversible-3-states-fewer-600 — non-progress subcases (entry 497)

Explicitly non-progress; own explicit definitions, not claimed as
the posed target. A universal reversible machine with 3 states and
fewer than 600 symbols is untouched.

Proved: backward determinism for a partial reversible step lifts to
every number of steps (distinct configurations never merge after the
same number of steps); iterating `m + n` steps splits; a
configuration returning after `n` steps returns after every multiple
of `n`; an injective binary block encoding of `s` symbols in `b`-bit
blocks forces `s ≤ 2 ^ b`, so any symbol count above 512 needs at
least 10-bit blocks and 3 states do not fit in 1 bit; a 3-state
machine on `s` symbols has exactly `3 * s` state–symbol keys, fewer
than 1800 exactly below 600 symbols.

GitHub all-search exact ID/title metadata only: upstream exact-ID
search returned 1 open review issue with the exact ID in its title —
the title was seen, no body was read, and nothing from it was used or
copied; all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo, no proofs/ path. Crowded at review level upstream,
no exact-ID proof path; Musemath-only regardless. Nothing upstream.
