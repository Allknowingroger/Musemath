# oeis-a361914.R1.H1 — subcases (explicitly non-progress)

Conclusion for b < 202, four chunks of 50
by interval_cases: composite 1+b+b^2
refuted by a factor certificate, prime
values refuted via c^4 <= p,
2^(l-1) <= p and l | p-1 (order of c
modulo p), remaining (c,l) pairs checked
by norm_num; b = 5 and b = 90 give
p = 31 and p = 8191. Plus factor
criterion, necessary conditions, and
congruence families b%7 in {2,4},
b%13 in {3,9}, b%19 in {7,11}.
Full step untouched: only the two known
solutions for b <= 10^6 / c <= 200000
outside Lean, general case is
Nagell-Ljunggren-type. Lean 4.33.1
exit 0, axioms standard, no
sorry/native_decide. Exact-ID search
4 child titles (2 open), no exact title;
variant crowded (7 titles/2 open) on
all-of-GitHub metadata search, disclosed
in README. Nothing upstream.
