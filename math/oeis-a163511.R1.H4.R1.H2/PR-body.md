# oeis-a163511.R1.H4.R1.H2 — subcases (explicitly non-progress)

Conclusion for every m when p is a
Mersenne-prime exponent in
{13,17,31,61,89,107,127,521,607,1279}:
2^p-1 is prime (Lucas-Lehmer norm_num
extension), so gcd(m^p,2^p-1) is 1 or
2^p-1, contradicting the gcd hypotheses.
Plus the criterion in general, necessary
conditions (1<m, prime q|m with
q|2^p-1 and q|3^p-1), and reachability
bound 2^(p-1)<=a. Full step untouched:
no pair satisfies all hypotheses for
allowed p<200, odd m<10000 outside Lean,
general case unresolved. Lean 4.33.1
exit 0, axioms standard, no
sorry/native_decide. Exact-ID search
2 child titles (closed), no exact title;
variant crowded (17 titles/3 open) on
all-of-GitHub metadata search, disclosed
in README. Nothing upstream.
