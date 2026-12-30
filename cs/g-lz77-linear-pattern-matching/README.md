# g-lz77-linear-pattern-matching — non-progress subcases (entry 490)

Own explicit definitions, explicitly non-progress; linear-time
pattern matching in LZ77-compressed text is untouched. No
algorithm and no running-time bound are given.

An occurrence is a position whose length-`m` window equals the
pattern. Proved: `occursAt_self`; `occursAt_nil`;
`length_le_of_occursAt`; `occursAt_append` (occurrences persist
under appending text); `occursAt_prepend` (occurrences shift under
prepending text); `occursAt_of_window_eq` (copy transfer: if the
window at a source position equals the window at an occurrence
position, the source is also an occurrence — the
secondary-occurrence mechanism for copied LZ77 phrases);
`chain_le` (iterating transfer to strictly earlier positions
terminates, `f k + k ≤ i`); `card_le_length_concat` (a
factorisation into nonempty phrases has `z ≤ n` phrases);
`crossing_mem_Ico` and `card_crossing_le` (starts of occurrences
crossing a fixed boundary `b` lie in `[b + 1 - m, b)`, at most
`m - 1` of them — the primary-occurrence bound per boundary);
`occursAt_replicate` (a constant pattern occurs at every legal
position of a constant text); `main_subcase`.

Side probes (not formalised, lz95_search.py): greedy LZ77 parsing
and occurrence classification on random, Fibonacci, Thue–Morse,
periodic, Markov and block texts. At `n = 2000` the phrase count
`z` ranged from `2` (`a^n`) and `5` (periodic) through `16`
(Fibonacci) and `21` (Thue–Morse) to `195` (random binary) and
`745` (random 26-letter). For patterns sampled as substrings,
primary (boundary-crossing) occurrences stayed `O(z)` with mean
at most about `0.8 z` in the tested cases, while secondary
occurrences dominated on structured texts (Fibonacci, `m = 10`:
mean `147.4` occurrences, `8.7` primary, `138.7` secondary,
`z = 15`; periodic: about `298` occurrences, about `1.3`
primary). Boundary near-candidate alignments (longest common
prefix at least `m / 2`) averaged at most about `1.6` per
boundary in the tested cases. Secondary source chains averaged
`3.2` steps on Fibonacci text (max `7`) but were long on periodic
text, where each transfer decreases the position by only the
period. No linear-time algorithm and no lower bound were found.

Scout disclosure: 8 sequential batches a–h (networks, data,
security, parallel, streaming, online, robotics, vision),
statement lines only via allowlist extraction, lease IDs saved
immediately to leasescs95.log; a/c/e/g stopped after two
`nothing_matches` each, b dealt 8, d dealt 5 plus `held_elsewhere`
deals, f dealt done atsp-subtour-factor-two (skipped) then two
`held_elsewhere`, h one `nothing_matches` then one unparseable
JSONDecodeError deal (no lease identifier saved, disclosed).
14 scout releases ok=True, othersWorking 0. Structural candidates
analysed/released, no claim: P-matrix LCP, triangle detection,
polytestable hereditary classification, tree edit distance,
deterministic static dictionaries, CONGEST SSSP, DFS in NC,
set agreement registers; done g-ip-proximity-delta-minus-1,
e-one-vs-two-cycles, e-ccv-nc, atsp-subtour-factor-two and
sync-cardoso-subset-bound avoided. Chosen
g-lz77-linear-pattern-matching (batch b, points 65,
othersWorking 0); two explicit-lease attempts were unparseable
during a desk outage (no lease identifier saved, disclosed), so
no working lease, PLAN/result notes, or release were possible.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs95.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
standard subsets/none exactly as printed (see checker output).
Early runs proof-script errors only (unused section variable,
append/prepend lemma forms, crossing-interval edge case,
unknown drop lemma name), fixed with no statement change except
the crossing interval corrected from `(b - m, b)` to
`[b + 1 - m, b)`, those runs' sorryAx not claimed; lake by elan
path. No handoffs/reviews/proof/PR bodies read or used, nothing
inadvertently seen.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 PRs/issues, all-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 10 hits path/repo only
(upstream statement path, data/cs_lean.json, dossier/data/atlas
mirrors, no proofs/ path). Verdict: non-duplicate, not crowded
by exact search, no proof on main by path metadata;
Musemath-only regardless, nothing upstream.
