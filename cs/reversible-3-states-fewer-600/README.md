# reversible-3-states-fewer-600 — non-progress subcases (entry 497)

Own explicit definitions, explicitly non-progress; a universal
reversible machine with 3 states and fewer than 600 symbols is
untouched. No universal machine, no construction below 600 symbols,
and no lower bound is given.

Proved: `eq_of_step_eq_some` (backward determinism for one step);
`eq_of_iter_eq_some` (backward determinism lifts to every number of
steps — distinct configurations never merge after the same number of
steps); `iter_add` (iterating `m + n` steps splits); 
`iter_mul_of_iter_eq_self` (a configuration returning after `n` steps
returns after every multiple of `n`); 
`card_le_pow_of_injective_encode` (an injective binary block encoding
of `s` symbols in `b`-bit blocks forces `s ≤ 2 ^ b`);
`not_injective_encode_600_9` and `not_injective_encode_of_512_lt`
(any symbol count above 512 needs at least 10-bit blocks);
`not_injective_encode_3_1` (3 states do not fit in 1 bit);
`card_keys` (exactly `3 * s` state–symbol keys); `keys_lt_1800`;
`keys_600`; `main_subcase`.

Side probes (not formalised, rev102_search.py): partial-injective
transition tables for 3 states number about `10 ^ 6150` at 599
symbols (necessary injectivity only), so counting does not obstruct a
smaller machine. Random partial-injective tables on ring tapes still
merge distinct configurations (2196 sampled merges at 2 symbols, tape
length 6; 797 at 3 symbols, length 5; 989 at 4 symbols, length 4),
so table injectivity alone is not configuration-level reversibility.
Block-encoding 600 symbols needs 10-bit blocks, and carrying the
block position in the finite control alone would need at least
`3 * 10 = 30` control situations, far more than 3 states. No
universal machine, no construction below 600 symbols, and no lower
bound was found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
search returned 1 open review issue with the exact ID in its title —
the title was seen, no body was read, and nothing from it was used or
copied; all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no proofs/ path. Verdict: crowded at review level upstream,
no exact-ID proof path; Musemath-only regardless. Nothing upstream.
