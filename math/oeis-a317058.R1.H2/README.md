# oeis-a317058.R1.H2 — structural criterion and finite-range subcase (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 2 ≤ n → ¬ (n + 1).Prime → Squarefree (n + 1) →
  ¬ (∑ i ∈ Finset.Icc 1 n, i ^ n) ≡ n [MOD n + 1]

`A317058Subcase.lean` proves honestly **non-progress**
subcases. Definitions are standard (`Nat.Prime`, `Squarefree`);
no custom definitions besides H2 itself.

Bounded audit: writing `m = n + 1`, for each prime `p ∣ m`
the sum modulo `p` is `0` if `p - 1 ∤ n` and `-(m / p)` if
`p - 1 ∣ n` (block decomposition over `ZMod p` plus
`FiniteField.sum_pow_units`). So the full statement is
equivalent to there being no `m` simultaneously Carmichael
(`p - 1 ∣ m - 1` for all `p ∣ m`) and Giuga
(`m / p ≡ 1 [MOD p]` for all `p ∣ m`); no elementary full
proof was found.

Proved instead:

1. `A317058.not_congr_of_good`: the conclusion whenever some
   prime divisor `p` of `n + 1` is good, i.e. `p - 1 ∤ n` or
   `(n + 1) / p % p ≠ 1`.
2. `A317058.h2_le_5000`: the conclusion for every `n ≥ 2`
   with `n + 1 ≤ 5000` composite and squarefree, by a
   2372-entry witness table `(m, p)` (`p` a good prime
   divisor of `m`) in ten range chunks, kernel-checked for
   entry validity plus coverage over `3 ≤ m ≤ 5000` using
   own trial-division primality (soundness proved) and
   squarefree checks (completeness proved).

The full H2 and `n + 1 > 5000` are untouched.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~1m22s; checker-output-24.txt in
the loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for
`not_congr_of_good` and `h2_le_5000`, none for table/coverage
checks. Three `haveI` style-linter warnings only. One Lean
file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix a649f75f, PLAN note #2801941);
handoffs/reviews not read or used; independent work. Nothing
submitted upstream (no fork blocker) — this verified
subcase is queued as Musemath entry 212 behind entries
203–211, whose GitHub approval cards expired; it must not
be claimed posted until its push is read back verified.

Scouting disclosure: stored candidate metadata reused first
(oeis-a066674, oeis-a144590, oeis-a056927 finite-range
subcases at best), then eight fresh step-deal batches a–h
(16 deals each, statement lines only, programmatically
filtered; JSONDecodeError deals a0, e13, e15, f0, h13, h15;
all scout releases ok=True; no proof/PR/reduction/handoff
bodies read). Most deals research-level or
definition-opaque; oeis-a159578 looked elementary but its
`primeSum`/`primeProduct` definitions were not in the dealt
statement lines, so it was skipped rather than assumed.
This candidate was then leased by explicit identifier.
