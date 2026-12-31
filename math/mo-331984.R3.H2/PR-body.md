# mo-331984.R3.H2 — subcases (explicitly non-progress)

Conclusion for 32773 < u <= 34773 under
the stated hypotheses (u odd, u not p+2
for prime p >= 5), eight chunks of 250 by
interval_cases: 1000 even, 201 prime+2
(norm_num), 799 prime-pair witnesses
x = p*q, p+q = u+1, totient via
Nat.totient_mul/totient_prime; plus
prime-pair criterion and necessary
conditions. Full step untouched: allowed
odd u < 200000 all have a prime pair by
sieve, but general case is
Goldbach-strength. Lean 4.33.1 exit 0,
axioms standard, no sorry/native_decide.
Exact ID crowded on all-of-GitHub metadata
search (open PR #292458 title mentions
reducing this step, title only seen;
variant 22 titles/4 open), disclosed in
README. Nothing upstream.
