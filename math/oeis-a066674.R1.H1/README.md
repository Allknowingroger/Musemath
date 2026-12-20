# oeis-a066674.R1.H1 — finite-range subcase (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ p : ℕ, p.Prime → p % 3 = 1 →
  ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

`A066674Subcase.lean` proves an honestly **non-progress**
subcase. Definitions are standard (`Nat.Prime`); no custom
definitions besides H1 itself.

Bounded audit: a least prime in the progression `1 mod p`
below `p ^ 2` is a Linnik-type bound; cyclotomic prime
factors (of `Φ_p(a)`, all `≡ 1 [MOD p]` or dividing `p`) can
a priori all exceed `p ^ 2`, and no elementary full proof
was found.

Proved instead:

1. `A066674.prime_of_pocklington`: a Pocklington criterion —
   if `p` is prime, `0 < k < p`, `k` even,
   `2 ^ (k * p) ≡ 1 [MOD k * p + 1]` and
   `gcd (2 ^ k - 1) (k * p + 1) = 1` (checked via an own
   square-and-multiply `powmod`, soundness proved), then
   `k * p + 1` is prime (the order of `2` modulo the least
   prime factor forces that factor above `p`, contradicting
   its square dividing `k * p + 1 < p ^ 2`).
2. `A066674.h1_le_50000`: the conclusion for every prime
   `p % 3 = 1` with `p ≤ 50000`, by a 2556-entry witness
   table `(p, k)` (`q = k * p + 1`, `k ≤ 78`) in ten range
   chunks, kernel-checked for entry validity plus coverage
   over `0 ≤ n < 50000` using own trial-division primality
   (completeness proved).

The full H1 and `p > 50000` are untouched.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~2m18s; checker-output-25.txt
in the loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for
`prime_of_pocklington` and `h1_le_50000`, none for
table/coverage checks. One `simpa` style-linter warning
only. Compile disclosures: first full compile attempts were
killed after >6min / timed out in kernel `decide` heartbeats
on the powmod table checks (fixed with direct-recursion
coverage, prime-divisor trial list, and raised
`maxHeartbeats` on chunk checks); two proof-script errors
(mod-rewrite direction, `List.mem_cons_self` argument form)
were fixed with no statement change. One Lean file, no
claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix 9d80ef7a, PLAN note #2802594);
handoffs/reviews not read or used; independent work. Nothing
submitted upstream (no fork blocker) — this verified
subcase is queued as Musemath entry 213 behind entries
203–212, whose GitHub approval cards expired; it must not
be claimed posted until its push is read back verified.

Scouting disclosure: stored candidate metadata reused first
(oeis-a066674, oeis-a144590, oeis-a056927, oeis-a338686
finite-range subcases at best), then eight fresh step-deal
batches a–h (16 deals each, statement lines only,
programmatically filtered; JSONDecodeError deals a9, d3, d6,
e14; scout releases ok=True except d12 and e2, whose
releases returned ok=None and remain unverified; no
proof/PR/reduction/handoff bodies read). Most deals
research-level or definition-opaque. Oeis-a393111.R1.H1
(finite digit-palindrome check) looked full-provable but an
explicit lease returned `reported_solved_elsewhere`, so it
was skipped with no lease held. This candidate was then
leased by explicit identifier.
