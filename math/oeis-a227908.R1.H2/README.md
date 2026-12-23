# oeis-a227908.R1.H2 — non-progress subcases (math, Lean)

Problem page: https://lefttosolve.com/p/oeis-a227908.R1.H2
Entry 337, math iteration 149.

Stated step H2: for every `n` with
`1 ≤ n`, `n ∉ {1, 16, 292}` and
`643 < n`, there are primes `p q` with
`p + q = 2 * n` and
`((p - 1) ^ 2 + q ^ 2).Prime`.

Genuine-solve steer: eight scout batches
a-h (statement-lines only, lease IDs saved
immediately to leases149.log; 63 scout
releases ok=True, one JSONDecodeError deal
h5 with no lease; oeis-a092938/a188542
not re-leased). Structural candidates
analysed/searched, released, no claim:
mse-3206134.R1.H2 palindrome product of
an arithmetic progression (no example in
bounded search; no term divisible by 5,
even-length palindrome divisible by 11
is consistent with the hypothesis, no
elementary closure); mo-273933.R1.H2
Fibonacci proper-divisor lcm times a
prime square not dividing `Nat.fib n`;
oeis-a235712.R1.H2 nonsquare `2 ^ p + 1`
mod `q` for prime `q ≡ 4 mod 5` (holds
for `q < 5000` in search, no elementary
construction); oeis-a321616.R1.H1
repunit `(a ^ p - 1) / (a - 1)` not prime
for prime `p = a ^ 2 + 1`, even nonsquare
`a ≥ 6` (small prime factors found for
several `a`, none below 2,000,000 for
`a = 10, 54`; order argument gives prime
divisors `≡ 1 mod p` but no elementary
compositeness proof). Other assessed not
taken: definition-opaque (a, Immortal,
IsDet01, IsSqfreeSemiprime, b, f, T,
collatzStep, OMA definitions, etc.) and
research/open (Parshin, Artin primitive
roots, Bateman-Horn, BSD, Goldbach-type,
Erdos variants, Hilbert sixteenth, etc.).

Chosen fallback: oeis-a227908.R1.H2,
explicit lease by identifier from scout
metadata (batch c deal 0, dealt lease
released), ID matched
character-for-character, lease prefix
7cd48ac6, PLAN #3032998, result
#3033350, working lease released ok=True.

Result explicitly non-progress:
conclusion for `643 < n ≤ 2643` by a
2000-entry certificate table `(n,p,cert)`,
eight chunks of 250, kernel-checked
validity+coverage (`p` and `2 * n - p` by
own trial division, soundness proved;
`cert` Pratt/Lucas tree for
`(p - 1) ^ 2 + (2 * n - p) ^ 2`, leaves
`≤ 20000`, own powmod, Mathlib
`lucas_primality`); criterion; necessary
both witnesses odd, below `2 * n`, value
odd. Full H2 untouched.

Verification: Lean/Mathlib v4.33.1,
`lake env lean` exit 0 (1m58s final,
checker-output-149.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), four linter warnings,
raised `maxRecDepth` and
`decide +kernel` disclosed. Axioms:
finite_range, h2_subcase
[propext, Classical.choice, Quot.sound];
criterion, necessary_of_witness
[propext, Quot.sound];
table1_check [propext]; table1_cov none.
Compile: first runs proof-script errors
only (entryOk obtain nesting, eq_two_or_odd
form, necessary ring form, omega needing
`hq.two_le`), fixed, no statement change.
Machinery adapted from own entry
oeis-a228431.R1.H2 (entry 316), disclosed.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
22). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 337 queued behind 336 in Musemath).
