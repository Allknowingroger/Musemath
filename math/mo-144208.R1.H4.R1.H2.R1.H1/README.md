# mo-144208.R1.H4.R1.H2.R1.H1 — subcases (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 5 →
  (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

`Mo144208Subcase.lean` proves honestly **non-progress**
subcases: (1) a structural reduction modulo `32` — under
the hypotheses, equality forces `c` odd and either
`n % 32 = 13` with `b % 8 = 4`, or `n % 32 = 29` with
`b % 8 = 0`, so the stated inequality holds in every
other case. The proof works in `ZMod 32`: exponents `≥ 5`
reduce modulo `8` (shifted into `8, …, 15`), a block of
`32` consecutive `e`-th powers sums to `0` for odd `e`
and to `16` for even `e`, the triangular number modulo
`32` is determined by `n % 64`, and the resulting finite
table (`R % 8 = 5`, `B, C < 8`) is kernel-checked;
(2) the stated inequality for `n ≤ 29` and `b ≤ 32`,
where the surviving cases `n = 13, 29` are excluded by a
64-entry modular-certificate table (moduli `11, 13, 17`),
kernel-checked for validity and coverage. The surviving
congruence classes with larger `n` or `b`, and hence the
full H1, are untouched. Definitions are standard; no
custom definitions besides H1 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~28s;
checker-output-34.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for all headline
theorems and table checks. `maxRecDepth` raised for the
certificate-table `decide` checks, disclosed in the
file; one unused-variable linter warning. One Lean file,
no claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease prefix
9187a864, PLAN note #2810780, result note #2810912,
working lease released ok=True); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 222 behind entries 203–221,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: six fresh sequential step-deal
batches a–f (cap set before scouting; 16 deals each,
statement lines only, programmatically filtered;
JSONDecodeError deals a6, b5, d11; lease IDs saved to
leases34.log immediately on each deal; all scout
releases ok=True, including a15, c0, c13, c14, d9, e4,
e14 whose first releases returned ok=None and were
retried once successfully; oeis-a092938 not re-leased;
no proof/PR/reduction/handoff bodies read). Assessed
not taken: oeis-a185351.R1.H1 (odd perfect), 
oeis-a273568.R2.H1, oeis-a099120.R1.H1 (kempner
definition opaque), oeis-a316141 lucas definition
opaque (stored, skipped), and other unbounded or
definition-opaque candidates. Compile: proof-script
errors only (decide free-variable, cast simp, Even
witness, doc-comment/set_option order, maxRecDepth),
fixed with no statement change.
