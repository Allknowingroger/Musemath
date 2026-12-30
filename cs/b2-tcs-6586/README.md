# b2-tcs-6586 — non-progress subcases (entry 510)

Own explicit definitions, explicitly non-progress; deterministic
linear-time construction of a static dictionary / perfect hash
function is untouched. No construction algorithm, running-time
bound or lower bound is proved.

Proved: a hash function injective on a key set `S` into `m` slots
forces `S.card ≤ m` (`card_le_of_injOn`), so fewer slots than keys
forces a collision (`exists_collision_of_card_gt`); a table storing
each key at its hash slot answers lookups correctly
(`lookup_eq_of_mem`) and never reports a non-key as present when its
entries come from `S` (`mem_of_lookup_eq`); an injective `b`-bit
encoding forces `S.card ≤ 2 ^ b` (`card_le_pow_two_of_injOn`), as do
`t` distinguishing binary probe outcomes
(`card_le_pow_two_of_probes`); adding a common displacement in
`ZMod m` preserves collisions exactly (`add_eq_add_iff`); keys can
abstractly be assigned bijectively to exactly `S.card` slots
(`exists_bijection_keys_slots`, no construction or running time);
there are `m ^ n` hash functions `Fin n → Fin m`
(`card_hash_functions`). `main_subcase` combines these.

Side probes (not formalised, dict115_search.py): single-level
FKS-style random hashing needed mean 108.6 trials to be
collision-free at `n = 16, m = 32` and hit a 5000-trial cap at
`n = 64, m = 128` and above; greedy bucket displacement succeeded
0/30 at load 1.0 and at most 10/30 at load 0.9; randomised cuckoo
hashing succeeded 39–47/50 at load 0.45–0.49 with rehashing on
failure. No deterministic linear-time construction and no lower
bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (1 non-matching counted only), all-GitHub exact-ID 0,
exact-title 0, repositories 0, code 9 hits path/repo only
(dossier/data/atlas mirrors), no `proofs/` path (no bodies read,
nothing used or copied). Verdict: non-duplicate, not crowded by
exact search, no proof on main by path metadata; Musemath-only
regardless. Nothing upstream.
