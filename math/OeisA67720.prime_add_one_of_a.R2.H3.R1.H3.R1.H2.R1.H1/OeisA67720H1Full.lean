import Mathlib.Tactic
import Mathlib.Data.Nat.Totient

/-!
# OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.H2.R1.H1
# — FULL proof of the stated step H1

Stated step H1: for all naturals `k p` with
`300 < k <= 600`, `3 <= k`, `k` odd,
`totient (k^2+1) = k * totient (k+1)`,
`k+1` not prime, at least 3 prime factors of
`k+1`, at least 4 prime factors of `k^2+1`,
`p` prime, `p % 4 = 1`, `p^2 ∣ k^2+1`,
`p ∣ totient (k+1)`,
`p ∣ (k - totient (k+1))^2 + 1`, a prime
`q ∣ k+1` with `p ∣ q-1`, a prime factor
`s` of `k^2+1` with `s % 4 = 1` and
factorization exponent 1, the squarefree-kernel
quotient dividing `totient (k+1)`,
`64 ∣ totient (k+1)`, and
`k+1 <= (k+1 - totient (k+1))^2`, conclude
`False`.

Genuine attempt (double thinking time): fresh
scout batch a dealt 8 step problems (cap 8);
the other seven were definition-opaque,
analytic or research/open (oeis-a224418
polynomial step, Erdos500 Turan step,
oeis-a118201 sequence step, Erdos680 prime-gap
step, OeisA247824 von Mangoldt step,
OeisA245211 definition-opaque,
oeis-a266003 descent step) and their scout
leases were released ok=True. This step was
kept on its dealt lease (othersWorking 0,
points 1), ID matched character-for-character.
Analysis outside Lean: the totient equation
alone never holds for odd `k` in `301..600`
(150 values; closest at `k = 555`, values
153120 vs 153180), so every other hypothesis
is redundant for this finite branch and the
full stated H1 follows. No size or 2-adic
argument separates the two sides in general
(the left side is smaller for 58 of the 150
values and larger for 92), so the proof
certifies each totient value from the prime
factorization of `k^2+1` and of `k+1`
(`Nat.totient_mul`, `Nat.totient_prime_pow`,
`Nat.totient_prime`, primality and coprimality
by `norm_num`), 300 lemmas, then dispatches
`k = 301..600` by `interval_cases`, even
cases contradicting oddness.

This is a full proof of H1 as stated, not a
subcase. No `sorry`/`native_decide`
(words in comment only).
-/

namespace OeisA67720H1

theorem totient_sq_add_one_301 : Nat.totient (301^2+1) = 44704 := by
  have h : 301^2+1 = 2 * 89 * 509 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_301 : Nat.totient (301+1) = 150 := by
  have h : 301+1 = 2 * 151 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_303 : Nat.totient (303^2+1) = 36720 := by
  have h : 303^2+1 = 2 * 5 * 9181 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_303 : Nat.totient (303+1) = 144 := by
  have h : 303+1 = 2^4 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_305 : Nat.totient (305^2+1) = 46080 := by
  have h : 305^2+1 = 2 * 193 * 241 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_305 : Nat.totient (305+1) = 96 := by
  have h : 305+1 = 2 * 3^2 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_307 : Nat.totient (307^2+1) = 33600 := by
  have h : 307^2+1 = 2 * 5^3 * 13 * 29 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_307 : Nat.totient (307+1) = 120 := by
  have h : 307+1 = 2^2 * 7 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_309 : Nat.totient (309^2+1) = 47740 := by
  have h : 309^2+1 = 2 * 47741 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_309 : Nat.totient (309+1) = 120 := by
  have h : 309+1 = 2 * 5 * 31 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_311 : Nat.totient (311^2+1) = 47872 := by
  have h : 311^2+1 = 2 * 137 * 353 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_311 : Nat.totient (311+1) = 96 := by
  have h : 311+1 = 2^3 * 3 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_313 : Nat.totient (313^2+1) = 38400 := by
  have h : 313^2+1 = 2 * 5 * 97 * 101 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_313 : Nat.totient (313+1) = 156 := by
  have h : 313+1 = 2 * 157 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_315 : Nat.totient (315^2+1) = 49612 := by
  have h : 315^2+1 = 2 * 49613 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_315 : Nat.totient (315+1) = 156 := by
  have h : 315+1 = 2^2 * 79 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_317 : Nat.totient (317^2+1) = 37056 := by
  have h : 317^2+1 = 2 * 5 * 13 * 773 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_317 : Nat.totient (317+1) = 104 := by
  have h : 317+1 = 2 * 3 * 53 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_319 : Nat.totient (319^2+1) = 46080 := by
  have h : 319^2+1 = 2 * 17 * 41 * 73 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_319 : Nat.totient (319+1) = 128 := by
  have h : 319+1 = 2^6 * 5 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_321 : Nat.totient (321^2+1) = 51520 := by
  have h : 321^2+1 = 2 * 51521 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_321 : Nat.totient (321+1) = 132 := by
  have h : 321+1 = 2 * 7 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_323 : Nat.totient (323^2+1) = 41728 := by
  have h : 323^2+1 = 2 * 5 * 10433 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_323 : Nat.totient (323+1) = 108 := by
  have h : 323+1 = 2^2 * 3^4 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_325 : Nat.totient (325^2+1) = 52812 := by
  have h : 325^2+1 = 2 * 52813 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_325 : Nat.totient (325+1) = 162 := by
  have h : 325+1 = 2 * 163 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_327 : Nat.totient (327^2+1) = 39168 := by
  have h : 327^2+1 = 2 * 5 * 17^2 * 37 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_327 : Nat.totient (327+1) = 160 := by
  have h : 327+1 = 2^3 * 41 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_329 : Nat.totient (329^2+1) = 54120 := by
  have h : 329^2+1 = 2 * 54121 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_329 : Nat.totient (329+1) = 80 := by
  have h : 329+1 = 2 * 3 * 5 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_331 : Nat.totient (331^2+1) = 52864 := by
  have h : 331^2+1 = 2 * 29 * 1889 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_331 : Nat.totient (331+1) = 164 := by
  have h : 331+1 = 2^2 * 83 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_333 : Nat.totient (333^2+1) = 40896 := by
  have h : 333^2+1 = 2 * 5 * 13 * 853 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_333 : Nat.totient (333+1) = 166 := by
  have h : 333+1 = 2 * 167 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_335 : Nat.totient (335^2+1) = 56112 := by
  have h : 335^2+1 = 2 * 56113 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_335 : Nat.totient (335+1) = 96 := by
  have h : 335+1 = 2^4 * 3 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_337 : Nat.totient (337^2+1) = 44160 := by
  have h : 337^2+1 = 2 * 5 * 41 * 277 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_337 : Nat.totient (337+1) = 156 := by
  have h : 337+1 = 2 * 13^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_339 : Nat.totient (339^2+1) = 55872 := by
  have h : 339^2+1 = 2 * 37 * 1553 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_339 : Nat.totient (339+1) = 128 := by
  have h : 339+1 = 2^2 * 5 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_341 : Nat.totient (341^2+1) = 56992 := by
  have h : 341^2+1 = 2 * 53 * 1097 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_341 : Nat.totient (341+1) = 108 := by
  have h : 341+1 = 2 * 3^2 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_343 : Nat.totient (343^2+1) = 43200 := by
  have h : 343^2+1 = 2 * 5^2 * 13 * 181 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_343 : Nat.totient (343+1) = 168 := by
  have h : 343+1 = 2^3 * 43 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_345 : Nat.totient (345^2+1) = 59512 := by
  have h : 345^2+1 = 2 * 59513 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_345 : Nat.totient (345+1) = 172 := by
  have h : 345+1 = 2 * 173 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_347 : Nat.totient (347^2+1) = 48160 := by
  have h : 347^2+1 = 2 * 5 * 12041 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_347 : Nat.totient (347+1) = 112 := by
  have h : 347+1 = 2^2 * 3 * 29 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_349 : Nat.totient (349^2+1) = 60900 := by
  have h : 349^2+1 = 2 * 60901 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_349 : Nat.totient (349+1) = 120 := by
  have h : 349+1 = 2 * 5^2 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_351 : Nat.totient (351^2+1) = 61104 := by
  have h : 351^2+1 = 2 * 229 * 269 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_351 : Nat.totient (351+1) = 160 := by
  have h : 351+1 = 2^5 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_353 : Nat.totient (353^2+1) = 46848 := by
  have h : 353^2+1 = 2 * 5 * 17 * 733 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_353 : Nat.totient (353+1) = 116 := by
  have h : 353+1 = 2 * 3 * 59 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_355 : Nat.totient (355^2+1) = 61920 := by
  have h : 355^2+1 = 2 * 61 * 1033 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_355 : Nat.totient (355+1) = 176 := by
  have h : 355+1 = 2^2 * 89 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_357 : Nat.totient (357^2+1) = 50960 := by
  have h : 357^2+1 = 2 * 5^2 * 2549 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_357 : Nat.totient (357+1) = 178 := by
  have h : 357+1 = 2 * 179 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_359 : Nat.totient (359^2+1) = 59472 := by
  have h : 359^2+1 = 2 * 13 * 4957 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_359 : Nat.totient (359+1) = 96 := by
  have h : 359+1 = 2^3 * 3^2 * 5 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_361 : Nat.totient (361^2+1) = 61312 := by
  have h : 361^2+1 = 2 * 17 * 3833 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_361 : Nat.totient (361+1) = 180 := by
  have h : 361+1 = 2 * 181 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_363 : Nat.totient (363^2+1) = 52704 := by
  have h : 363^2+1 = 2 * 5 * 13177 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_363 : Nat.totient (363+1) = 144 := by
  have h : 363+1 = 2^2 * 7 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_365 : Nat.totient (365^2+1) = 64288 := by
  have h : 365^2+1 = 2 * 29 * 2297 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_365 : Nat.totient (365+1) = 120 := by
  have h : 365+1 = 2 * 3 * 61 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_367 : Nat.totient (367^2+1) = 53872 := by
  have h : 367^2+1 = 2 * 5 * 13469 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_367 : Nat.totient (367+1) = 176 := by
  have h : 367+1 = 2^4 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_369 : Nat.totient (369^2+1) = 62832 := by
  have h : 369^2+1 = 2 * 13 * 5237 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_369 : Nat.totient (369+1) = 144 := by
  have h : 369+1 = 2 * 5 * 37 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_371 : Nat.totient (371^2+1) = 68820 := by
  have h : 371^2+1 = 2 * 68821 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_371 : Nat.totient (371+1) = 120 := by
  have h : 371+1 = 2^2 * 3 * 31 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_373 : Nat.totient (373^2+1) = 55648 := by
  have h : 373^2+1 = 2 * 5 * 13913 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_373 : Nat.totient (373+1) = 160 := by
  have h : 373+1 = 2 * 11 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_375 : Nat.totient (375^2+1) = 70312 := by
  have h : 375^2+1 = 2 * 70313 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_375 : Nat.totient (375+1) = 184 := by
  have h : 375+1 = 2^3 * 47 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_377 : Nat.totient (377^2+1) = 55680 := by
  have h : 377^2+1 = 2 * 5 * 61 * 233 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_377 : Nat.totient (377+1) = 108 := by
  have h : 377+1 = 2 * 3^3 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_379 : Nat.totient (379^2+1) = 71820 := by
  have h : 379^2+1 = 2 * 71821 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_379 : Nat.totient (379+1) = 144 := by
  have h : 379+1 = 2^2 * 5 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_381 : Nat.totient (381^2+1) = 72000 := by
  have h : 381^2+1 = 2 * 181 * 401 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_381 : Nat.totient (381+1) = 190 := by
  have h : 381+1 = 2 * 191 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_383 : Nat.totient (383^2+1) = 58672 := by
  have h : 383^2+1 = 2 * 5 * 14669 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_383 : Nat.totient (383+1) = 128 := by
  have h : 383+1 = 2^7 * 3 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_385 : Nat.totient (385^2+1) = 68400 := by
  have h : 385^2+1 = 2 * 13 * 5701 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_385 : Nat.totient (385+1) = 192 := by
  have h : 385+1 = 2 * 193 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_387 : Nat.totient (387^2+1) = 56320 := by
  have h : 387^2+1 = 2 * 5 * 17 * 881 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_387 : Nat.totient (387+1) = 192 := by
  have h : 387+1 = 2^2 * 97 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_389 : Nat.totient (389^2+1) = 73024 := by
  have h : 389^2+1 = 2 * 29 * 2609 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_389 : Nat.totient (389+1) = 96 := by
  have h : 389+1 = 2 * 3 * 5 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_391 : Nat.totient (391^2+1) = 76440 := by
  have h : 391^2+1 = 2 * 76441 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_391 : Nat.totient (391+1) = 168 := by
  have h : 391+1 = 2^3 * 7^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_393 : Nat.totient (393^2+1) = 61760 := by
  have h : 393^2+1 = 2 * 5^2 * 3089 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_393 : Nat.totient (393+1) = 196 := by
  have h : 393+1 = 2 * 197 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_395 : Nat.totient (395^2+1) = 67584 := by
  have h : 395^2+1 = 2 * 13 * 17 * 353 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_395 : Nat.totient (395+1) = 120 := by
  have h : 395+1 = 2^2 * 3^2 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_397 : Nat.totient (397^2+1) = 63040 := by
  have h : 397^2+1 = 2 * 5 * 15761 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_397 : Nat.totient (397+1) = 198 := by
  have h : 397+1 = 2 * 199 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_399 : Nat.totient (399^2+1) = 79600 := by
  have h : 399^2+1 = 2 * 79601 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_399 : Nat.totient (399+1) = 160 := by
  have h : 399+1 = 2^4 * 5^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_401 : Nat.totient (401^2+1) = 74880 := by
  have h : 401^2+1 = 2 * 37 * 41 * 53 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_401 : Nat.totient (401+1) = 132 := by
  have h : 401+1 = 2 * 3 * 67 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_403 : Nat.totient (403^2+1) = 63936 := by
  have h : 403^2+1 = 2 * 5 * 109 * 149 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_403 : Nat.totient (403+1) = 200 := by
  have h : 403+1 = 2^2 * 101 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_405 : Nat.totient (405^2+1) = 82012 := by
  have h : 405^2+1 = 2 * 82013 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_405 : Nat.totient (405+1) = 168 := by
  have h : 405+1 = 2 * 7 * 29 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_407 : Nat.totient (407^2+1) = 66240 := by
  have h : 407^2+1 = 2 * 5^2 * 3313 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_407 : Nat.totient (407+1) = 128 := by
  have h : 407+1 = 2^3 * 3 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_409 : Nat.totient (409^2+1) = 83640 := by
  have h : 409^2+1 = 2 * 83641 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_409 : Nat.totient (409+1) = 160 := by
  have h : 409+1 = 2 * 5 * 41 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_411 : Nat.totient (411^2+1) = 76032 := by
  have h : 411^2+1 = 2 * 13 * 73 * 89 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_411 : Nat.totient (411+1) = 204 := by
  have h : 411+1 = 2^2 * 103 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_413 : Nat.totient (413^2+1) = 66240 := by
  have h : 413^2+1 = 2 * 5 * 37 * 461 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_413 : Nat.totient (413+1) = 132 := by
  have h : 413+1 = 2 * 3^2 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_415 : Nat.totient (415^2+1) = 86112 := by
  have h : 415^2+1 = 2 * 86113 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_415 : Nat.totient (415+1) = 192 := by
  have h : 415+1 = 2^5 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_417 : Nat.totient (417^2+1) = 69552 := by
  have h : 417^2+1 = 2 * 5 * 17389 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_417 : Nat.totient (417+1) = 180 := by
  have h : 417+1 = 2 * 11 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_419 : Nat.totient (419^2+1) = 85600 := by
  have h : 419^2+1 = 2 * 41 * 2141 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_419 : Nat.totient (419+1) = 96 := by
  have h : 419+1 = 2^2 * 3 * 5 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_421 : Nat.totient (421^2+1) = 76800 := by
  have h : 421^2+1 = 2 * 13 * 17 * 401 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_421 : Nat.totient (421+1) = 210 := by
  have h : 421+1 = 2 * 211 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_423 : Nat.totient (423^2+1) = 68992 := by
  have h : 423^2+1 = 2 * 5 * 29 * 617 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_423 : Nat.totient (423+1) = 208 := by
  have h : 423+1 = 2^3 * 53 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_425 : Nat.totient (425^2+1) = 90312 := by
  have h : 425^2+1 = 2 * 90313 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_425 : Nat.totient (425+1) = 140 := by
  have h : 425+1 = 2 * 3 * 71 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_427 : Nat.totient (427^2+1) = 72928 := by
  have h : 427^2+1 = 2 * 5 * 18233 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_427 : Nat.totient (427+1) = 212 := by
  have h : 427+1 = 2^2 * 107 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_429 : Nat.totient (429^2+1) = 86592 := by
  have h : 429^2+1 = 2 * 17 * 5413 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_429 : Nat.totient (429+1) = 168 := by
  have h : 429+1 = 2 * 5 * 43 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_431 : Nat.totient (431^2+1) = 92272 := by
  have h : 431^2+1 = 2 * 293 * 317 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_431 : Nat.totient (431+1) = 144 := by
  have h : 431+1 = 2^4 * 3^3 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_433 : Nat.totient (433^2+1) = 74992 := by
  have h : 433^2+1 = 2 * 5 * 18749 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_433 : Nat.totient (433+1) = 180 := by
  have h : 433+1 = 2 * 7 * 31 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_435 : Nat.totient (435^2+1) = 94612 := by
  have h : 435^2+1 = 2 * 94613 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_435 : Nat.totient (435+1) = 216 := by
  have h : 435+1 = 2^2 * 109 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_437 : Nat.totient (437^2+1) = 69888 := by
  have h : 437^2+1 = 2 * 5 * 13^2 * 113 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_437 : Nat.totient (437+1) = 144 := by
  have h : 437+1 = 2 * 3 * 73 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_439 : Nat.totient (439^2+1) = 95632 := by
  have h : 439^2+1 = 2 * 173 * 557 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_439 : Nat.totient (439+1) = 160 := by
  have h : 439+1 = 2^3 * 5 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_441 : Nat.totient (441^2+1) = 97240 := by
  have h : 441^2+1 = 2 * 97241 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_441 : Nat.totient (441+1) = 192 := by
  have h : 441+1 = 2 * 13 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_443 : Nat.totient (443^2+1) = 78000 := by
  have h : 443^2+1 = 2 * 5^4 * 157 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_443 : Nat.totient (443+1) = 144 := by
  have h : 443+1 = 2^2 * 3 * 37 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_445 : Nat.totient (445^2+1) = 99012 := by
  have h : 445^2+1 = 2 * 99013 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_445 : Nat.totient (445+1) = 222 := by
  have h : 445+1 = 2 * 223 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_447 : Nat.totient (447^2+1) = 69888 := by
  have h : 447^2+1 = 2 * 5 * 13 * 29 * 53 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_447 : Nat.totient (447+1) = 192 := by
  have h : 447+1 = 2^6 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_449 : Nat.totient (449^2+1) = 100800 := by
  have h : 449^2+1 = 2 * 100801 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_449 : Nat.totient (449+1) = 120 := by
  have h : 449+1 = 2 * 3^2 * 5^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_451 : Nat.totient (451^2+1) = 101700 := by
  have h : 451^2+1 = 2 * 101701 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_451 : Nat.totient (451+1) = 224 := by
  have h : 451+1 = 2^2 * 113 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_453 : Nat.totient (453^2+1) = 82080 := by
  have h : 453^2+1 = 2 * 5 * 20521 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_453 : Nat.totient (453+1) = 226 := by
  have h : 453+1 = 2 * 227 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_455 : Nat.totient (455^2+1) = 97408 := by
  have h : 455^2+1 = 2 * 17 * 6089 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_455 : Nat.totient (455+1) = 144 := by
  have h : 455+1 = 2^3 * 3 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_457 : Nat.totient (457^2+1) = 83520 := by
  have h : 457^2+1 = 2 * 5^2 * 4177 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_457 : Nat.totient (457+1) = 228 := by
  have h : 457+1 = 2 * 229 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_459 : Nat.totient (459^2+1) = 105340 := by
  have h : 459^2+1 = 2 * 105341 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_459 : Nat.totient (459+1) = 176 := by
  have h : 459+1 = 2^2 * 5 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_461 : Nat.totient (461^2+1) = 106260 := by
  have h : 461^2+1 = 2 * 106261 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_461 : Nat.totient (461+1) = 120 := by
  have h : 461+1 = 2 * 3 * 7 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_463 : Nat.totient (463^2+1) = 73728 := by
  have h : 463^2+1 = 2 * 5 * 13 * 17 * 97 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_463 : Nat.totient (463+1) = 224 := by
  have h : 463+1 = 2^4 * 29 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_465 : Nat.totient (465^2+1) = 106560 := by
  have h : 465^2+1 = 2 * 73 * 1481 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_465 : Nat.totient (465+1) = 232 := by
  have h : 465+1 = 2 * 233 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_467 : Nat.totient (467^2+1) = 86016 := by
  have h : 467^2+1 = 2 * 5 * 113 * 193 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_467 : Nat.totient (467+1) = 144 := by
  have h : 467+1 = 2^2 * 3^2 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_469 : Nat.totient (469^2+1) = 108864 := by
  have h : 469^2+1 = 2 * 109 * 1009 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_469 : Nat.totient (469+1) = 184 := by
  have h : 469+1 = 2 * 5 * 47 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_471 : Nat.totient (471^2+1) = 110920 := by
  have h : 471^2+1 = 2 * 110921 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_471 : Nat.totient (471+1) = 232 := by
  have h : 471+1 = 2^3 * 59 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_473 : Nat.totient (473^2+1) = 82560 := by
  have h : 473^2+1 = 2 * 5 * 13 * 1721 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_473 : Nat.totient (473+1) = 156 := by
  have h : 473+1 = 2 * 3 * 79 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_475 : Nat.totient (475^2+1) = 109728 := by
  have h : 475^2+1 = 2 * 37 * 3049 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_475 : Nat.totient (475+1) = 192 := by
  have h : 475+1 = 2^2 * 7 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_477 : Nat.totient (477^2+1) = 89280 := by
  have h : 477^2+1 = 2 * 5 * 61 * 373 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_477 : Nat.totient (477+1) = 238 := by
  have h : 477+1 = 2 * 239 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_479 : Nat.totient (479^2+1) = 113344 := by
  have h : 479^2+1 = 2 * 89 * 1289 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_479 : Nat.totient (479+1) = 128 := by
  have h : 479+1 = 2^5 * 3 * 5 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_481 : Nat.totient (481^2+1) = 111664 := by
  have h : 481^2+1 = 2 * 29 * 3989 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_481 : Nat.totient (481+1) = 240 := by
  have h : 481+1 = 2 * 241 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_483 : Nat.totient (483^2+1) = 90880 := by
  have h : 483^2+1 = 2 * 5 * 41 * 569 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_483 : Nat.totient (483+1) = 220 := by
  have h : 483+1 = 2^2 * 11^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_485 : Nat.totient (485^2+1) = 116928 := by
  have h : 485^2+1 = 2 * 337 * 349 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_485 : Nat.totient (485+1) = 162 := by
  have h : 485+1 = 2 * 3^5 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_487 : Nat.totient (487^2+1) = 92160 := by
  have h : 487^2+1 = 2 * 5 * 37 * 641 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_487 : Nat.totient (487+1) = 240 := by
  have h : 487+1 = 2^3 * 61 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_489 : Nat.totient (489^2+1) = 103680 := by
  have h : 489^2+1 = 2 * 13 * 17 * 541 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_489 : Nat.totient (489+1) = 168 := by
  have h : 489+1 = 2 * 5 * 7^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_491 : Nat.totient (491^2+1) = 119584 := by
  have h : 491^2+1 = 2 * 149 * 809 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_491 : Nat.totient (491+1) = 160 := by
  have h : 491+1 = 2^2 * 3 * 41 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_493 : Nat.totient (493^2+1) = 97200 := by
  have h : 493^2+1 = 2 * 5^2 * 4861 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_493 : Nat.totient (493+1) = 216 := by
  have h : 493+1 = 2 * 13 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_495 : Nat.totient (495^2+1) = 121200 := by
  have h : 495^2+1 = 2 * 101 * 1213 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_495 : Nat.totient (495+1) = 240 := by
  have h : 495+1 = 2^4 * 31 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_497 : Nat.totient (497^2+1) = 92928 := by
  have h : 497^2+1 = 2 * 5 * 17 * 1453 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_497 : Nat.totient (497+1) = 164 := by
  have h : 497+1 = 2 * 3 * 83 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_499 : Nat.totient (499^2+1) = 112320 := by
  have h : 499^2+1 = 2 * 13 * 61 * 157 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_499 : Nat.totient (499+1) = 200 := by
  have h : 499+1 = 2^2 * 5^3 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_501 : Nat.totient (501^2+1) = 122400 := by
  have h : 501^2+1 = 2 * 41 * 3061 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_501 : Nat.totient (501+1) = 250 := by
  have h : 501+1 = 2 * 251 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_503 : Nat.totient (503^2+1) = 101200 := by
  have h : 503^2+1 = 2 * 5 * 25301 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_503 : Nat.totient (503+1) = 144 := by
  have h : 503+1 = 2^3 * 3^2 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_505 : Nat.totient (505^2+1) = 123088 := by
  have h : 505^2+1 = 2 * 29 * 4397 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_505 : Nat.totient (505+1) = 220 := by
  have h : 505+1 = 2 * 11 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_507 : Nat.totient (507^2+1) = 99840 := by
  have h : 507^2+1 = 2 * 5^2 * 53 * 97 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_507 : Nat.totient (507+1) = 252 := by
  have h : 507+1 = 2^2 * 127 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_509 : Nat.totient (509^2+1) = 128800 := by
  have h : 509^2+1 = 2 * 281 * 461 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_509 : Nat.totient (509+1) = 128 := by
  have h : 509+1 = 2 * 3 * 5 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_511 : Nat.totient (511^2+1) = 129472 := by
  have h : 511^2+1 = 2 * 137 * 953 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_511 : Nat.totient (511+1) = 256 := by
  have h : 511+1 = 2^9 := by norm_num
  rw [h, Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_513 : Nat.totient (513^2+1) = 105264 := by
  have h : 513^2+1 = 2 * 5 * 26317 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_513 : Nat.totient (513+1) = 256 := by
  have h : 513+1 = 2 * 257 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_515 : Nat.totient (515^2+1) = 121200 := by
  have h : 515^2+1 = 2 * 13 * 101^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_add_one_515 : Nat.totient (515+1) = 168 := by
  have h : 515+1 = 2^2 * 3 * 43 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_517 : Nat.totient (517^2+1) = 106912 := by
  have h : 517^2+1 = 2 * 5 * 26729 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_517 : Nat.totient (517+1) = 216 := by
  have h : 517+1 = 2 * 7 * 37 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_519 : Nat.totient (519^2+1) = 134680 := by
  have h : 519^2+1 = 2 * 134681 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_519 : Nat.totient (519+1) = 192 := by
  have h : 519+1 = 2^3 * 5 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_521 : Nat.totient (521^2+1) = 135720 := by
  have h : 521^2+1 = 2 * 135721 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_521 : Nat.totient (521+1) = 168 := by
  have h : 521+1 = 2 * 3^2 * 29 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_523 : Nat.totient (523^2+1) = 102912 := by
  have h : 523^2+1 = 2 * 5 * 17 * 1609 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_523 : Nat.totient (523+1) = 260 := by
  have h : 523+1 = 2^2 * 131 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_525 : Nat.totient (525^2+1) = 127200 := by
  have h : 525^2+1 = 2 * 13 * 10601 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_525 : Nat.totient (525+1) = 262 := by
  have h : 525+1 = 2 * 263 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_527 : Nat.totient (527^2+1) = 111088 := by
  have h : 527^2+1 = 2 * 5 * 27773 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_527 : Nat.totient (527+1) = 160 := by
  have h : 527+1 = 2^4 * 3 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_529 : Nat.totient (529^2+1) = 139920 := by
  have h : 529^2+1 = 2 * 139921 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_529 : Nat.totient (529+1) = 208 := by
  have h : 529+1 = 2 * 5 * 53 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_531 : Nat.totient (531^2+1) = 132672 := by
  have h : 531^2+1 = 2 * 17 * 8293 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_531 : Nat.totient (531+1) = 216 := by
  have h : 531+1 = 2^2 * 7 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_533 : Nat.totient (533^2+1) = 113632 := by
  have h : 533^2+1 = 2 * 5 * 28409 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_533 : Nat.totient (533+1) = 176 := by
  have h : 533+1 = 2 * 3 * 89 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_535 : Nat.totient (535^2+1) = 143112 := by
  have h : 535^2+1 = 2 * 143113 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_535 : Nat.totient (535+1) = 264 := by
  have h : 535+1 = 2^3 * 67 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_537 : Nat.totient (537^2+1) = 115344 := by
  have h : 537^2+1 = 2 * 5 * 28837 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_537 : Nat.totient (537+1) = 268 := by
  have h : 537+1 = 2 * 269 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_539 : Nat.totient (539^2+1) = 140224 := by
  have h : 539^2+1 = 2 * 29 * 5009 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_539 : Nat.totient (539+1) = 144 := by
  have h : 539+1 = 2^2 * 3^3 * 5 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_541 : Nat.totient (541^2+1) = 135072 := by
  have h : 541^2+1 = 2 * 13 * 11257 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_541 : Nat.totient (541+1) = 270 := by
  have h : 541+1 = 2 * 271 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_543 : Nat.totient (543^2+1) = 117920 := by
  have h : 543^2+1 = 2 * 5^2 * 5897 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_543 : Nat.totient (543+1) = 256 := by
  have h : 543+1 = 2^5 * 17 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_545 : Nat.totient (545^2+1) = 148512 := by
  have h : 545^2+1 = 2 * 148513 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_545 : Nat.totient (545+1) = 144 := by
  have h : 545+1 = 2 * 3 * 7 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_547 : Nat.totient (547^2+1) = 119680 := by
  have h : 547^2+1 = 2 * 5 * 29921 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_547 : Nat.totient (547+1) = 272 := by
  have h : 547+1 = 2^2 * 137 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_549 : Nat.totient (549^2+1) = 146592 := by
  have h : 549^2+1 = 2 * 37 * 4073 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_549 : Nat.totient (549+1) = 200 := by
  have h : 549+1 = 2 * 5^2 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_551 : Nat.totient (551^2+1) = 140112 := by
  have h : 551^2+1 = 2 * 13 * 11677 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_551 : Nat.totient (551+1) = 176 := by
  have h : 551+1 = 2^3 * 3 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_553 : Nat.totient (553^2+1) = 119808 := by
  have h : 553^2+1 = 2 * 5 * 53 * 577 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_553 : Nat.totient (553+1) = 276 := by
  have h : 553+1 = 2 * 277 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_555 : Nat.totient (555^2+1) = 153120 := by
  have h : 555^2+1 = 2 * 233 * 661 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_555 : Nat.totient (555+1) = 276 := by
  have h : 555+1 = 2^2 * 139 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_557 : Nat.totient (557^2+1) = 115200 := by
  have h : 557^2+1 = 2 * 5^3 * 17 * 73 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_557 : Nat.totient (557+1) = 180 := by
  have h : 557+1 = 2 * 3^2 * 31 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_559 : Nat.totient (559^2+1) = 156240 := by
  have h : 559^2+1 = 2 * 156241 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_559 : Nat.totient (559+1) = 192 := by
  have h : 559+1 = 2^4 * 5 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_561 : Nat.totient (561^2+1) = 153072 := by
  have h : 561^2+1 = 2 * 37 * 4253 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_561 : Nat.totient (561+1) = 280 := by
  have h : 561+1 = 2 * 281 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_563 : Nat.totient (563^2+1) = 122304 := by
  have h : 563^2+1 = 2 * 5 * 29 * 1093 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_563 : Nat.totient (563+1) = 184 := by
  have h : 563+1 = 2^2 * 3 * 47 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_565 : Nat.totient (565^2+1) = 145920 := by
  have h : 565^2+1 = 2 * 17 * 41 * 229 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_565 : Nat.totient (565+1) = 282 := by
  have h : 565+1 = 2 * 283 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_567 : Nat.totient (567^2+1) = 118656 := by
  have h : 567^2+1 = 2 * 5 * 13 * 2473 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_567 : Nat.totient (567+1) = 280 := by
  have h : 567+1 = 2^3 * 71 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_569 : Nat.totient (569^2+1) = 161880 := by
  have h : 569^2+1 = 2 * 161881 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_569 : Nat.totient (569+1) = 144 := by
  have h : 569+1 = 2 * 3 * 5 * 19 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_571 : Nat.totient (571^2+1) = 163020 := by
  have h : 571^2+1 = 2 * 163021 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_571 : Nat.totient (571+1) = 240 := by
  have h : 571+1 = 2^2 * 11 * 13 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_573 : Nat.totient (573^2+1) = 131328 := by
  have h : 573^2+1 = 2 * 5 * 32833 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_573 : Nat.totient (573+1) = 240 := by
  have h : 573+1 = 2 * 7 * 41 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_575 : Nat.totient (575^2+1) = 165312 := by
  have h : 575^2+1 = 2 * 165313 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_575 : Nat.totient (575+1) = 192 := by
  have h : 575+1 = 2^6 * 3^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_577 : Nat.totient (577^2+1) = 122304 := by
  have h : 577^2+1 = 2 * 5 * 13^2 * 197 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_577 : Nat.totient (577+1) = 272 := by
  have h : 577+1 = 2 * 17^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_579 : Nat.totient (579^2+1) = 167620 := by
  have h : 579^2+1 = 2 * 167621 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_579 : Nat.totient (579+1) = 224 := by
  have h : 579+1 = 2^2 * 5 * 29 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_581 : Nat.totient (581^2+1) = 168780 := by
  have h : 581^2+1 = 2 * 168781 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_581 : Nat.totient (581+1) = 192 := by
  have h : 581+1 = 2 * 3 * 97 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_583 : Nat.totient (583^2+1) = 132480 := by
  have h : 583^2+1 = 2 * 5 * 41 * 829 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_583 : Nat.totient (583+1) = 288 := by
  have h : 583+1 = 2^3 * 73 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_585 : Nat.totient (585^2+1) = 169728 := by
  have h : 585^2+1 = 2 * 137 * 1249 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_585 : Nat.totient (585+1) = 292 := by
  have h : 585+1 = 2 * 293 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_587 : Nat.totient (587^2+1) = 137824 := by
  have h : 587^2+1 = 2 * 5 * 34457 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_587 : Nat.totient (587+1) = 168 := by
  have h : 587+1 = 2^2 * 3 * 7^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num
theorem totient_sq_add_one_589 : Nat.totient (589^2+1) = 171424 := by
  have h : 589^2+1 = 2 * 89 * 1949 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_589 : Nat.totient (589+1) = 232 := by
  have h : 589+1 = 2 * 5 * 59 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_591 : Nat.totient (591^2+1) = 164352 := by
  have h : 591^2+1 = 2 * 17 * 10273 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_591 : Nat.totient (591+1) = 288 := by
  have h : 591+1 = 2^4 * 37 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_593 : Nat.totient (593^2+1) = 129600 := by
  have h : 593^2+1 = 2 * 5^2 * 13 * 541 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_add_one_593 : Nat.totient (593+1) = 180 := by
  have h : 593+1 = 2 * 3^3 * 11 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_595 : Nat.totient (595^2+1) = 177012 := by
  have h : 595^2+1 = 2 * 177013 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_595 : Nat.totient (595+1) = 296 := by
  have h : 595+1 = 2^2 * 149 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num)]
  norm_num
theorem totient_sq_add_one_597 : Nat.totient (597^2+1) = 137536 := by
  have h : 597^2+1 = 2 * 5 * 29 * 1229 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_597 : Nat.totient (597+1) = 264 := by
  have h : 597+1 = 2 * 13 * 23 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_sq_add_one_599 : Nat.totient (599^2+1) = 165120 := by
  have h : 599^2+1 = 2 * 17 * 61 * 173 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
theorem totient_add_one_599 : Nat.totient (599+1) = 160 := by
  have h : 599+1 = 2^3 * 3 * 5^2 := by norm_num
  rw [h, Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_mul (by norm_num [Nat.Coprime]), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]
  norm_num

theorem totient_ne {k : ℕ} (hlo : 300 < k) (hhi : k ≤ 600)
    (hodd : Odd k) :
    (k ^ 2 + 1).totient ≠ k * (k + 1).totient := by
  interval_cases k
  · rw [totient_sq_add_one_301, totient_add_one_301]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_303, totient_add_one_303]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_305, totient_add_one_305]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_307, totient_add_one_307]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_309, totient_add_one_309]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_311, totient_add_one_311]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_313, totient_add_one_313]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_315, totient_add_one_315]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_317, totient_add_one_317]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_319, totient_add_one_319]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_321, totient_add_one_321]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_323, totient_add_one_323]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_325, totient_add_one_325]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_327, totient_add_one_327]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_329, totient_add_one_329]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_331, totient_add_one_331]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_333, totient_add_one_333]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_335, totient_add_one_335]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_337, totient_add_one_337]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_339, totient_add_one_339]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_341, totient_add_one_341]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_343, totient_add_one_343]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_345, totient_add_one_345]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_347, totient_add_one_347]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_349, totient_add_one_349]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_351, totient_add_one_351]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_353, totient_add_one_353]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_355, totient_add_one_355]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_357, totient_add_one_357]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_359, totient_add_one_359]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_361, totient_add_one_361]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_363, totient_add_one_363]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_365, totient_add_one_365]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_367, totient_add_one_367]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_369, totient_add_one_369]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_371, totient_add_one_371]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_373, totient_add_one_373]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_375, totient_add_one_375]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_377, totient_add_one_377]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_379, totient_add_one_379]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_381, totient_add_one_381]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_383, totient_add_one_383]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_385, totient_add_one_385]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_387, totient_add_one_387]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_389, totient_add_one_389]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_391, totient_add_one_391]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_393, totient_add_one_393]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_395, totient_add_one_395]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_397, totient_add_one_397]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_399, totient_add_one_399]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_401, totient_add_one_401]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_403, totient_add_one_403]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_405, totient_add_one_405]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_407, totient_add_one_407]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_409, totient_add_one_409]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_411, totient_add_one_411]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_413, totient_add_one_413]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_415, totient_add_one_415]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_417, totient_add_one_417]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_419, totient_add_one_419]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_421, totient_add_one_421]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_423, totient_add_one_423]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_425, totient_add_one_425]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_427, totient_add_one_427]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_429, totient_add_one_429]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_431, totient_add_one_431]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_433, totient_add_one_433]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_435, totient_add_one_435]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_437, totient_add_one_437]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_439, totient_add_one_439]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_441, totient_add_one_441]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_443, totient_add_one_443]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_445, totient_add_one_445]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_447, totient_add_one_447]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_449, totient_add_one_449]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_451, totient_add_one_451]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_453, totient_add_one_453]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_455, totient_add_one_455]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_457, totient_add_one_457]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_459, totient_add_one_459]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_461, totient_add_one_461]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_463, totient_add_one_463]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_465, totient_add_one_465]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_467, totient_add_one_467]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_469, totient_add_one_469]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_471, totient_add_one_471]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_473, totient_add_one_473]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_475, totient_add_one_475]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_477, totient_add_one_477]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_479, totient_add_one_479]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_481, totient_add_one_481]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_483, totient_add_one_483]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_485, totient_add_one_485]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_487, totient_add_one_487]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_489, totient_add_one_489]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_491, totient_add_one_491]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_493, totient_add_one_493]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_495, totient_add_one_495]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_497, totient_add_one_497]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_499, totient_add_one_499]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_501, totient_add_one_501]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_503, totient_add_one_503]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_505, totient_add_one_505]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_507, totient_add_one_507]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_509, totient_add_one_509]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_511, totient_add_one_511]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_513, totient_add_one_513]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_515, totient_add_one_515]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_517, totient_add_one_517]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_519, totient_add_one_519]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_521, totient_add_one_521]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_523, totient_add_one_523]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_525, totient_add_one_525]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_527, totient_add_one_527]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_529, totient_add_one_529]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_531, totient_add_one_531]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_533, totient_add_one_533]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_535, totient_add_one_535]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_537, totient_add_one_537]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_539, totient_add_one_539]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_541, totient_add_one_541]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_543, totient_add_one_543]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_545, totient_add_one_545]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_547, totient_add_one_547]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_549, totient_add_one_549]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_551, totient_add_one_551]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_553, totient_add_one_553]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_555, totient_add_one_555]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_557, totient_add_one_557]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_559, totient_add_one_559]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_561, totient_add_one_561]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_563, totient_add_one_563]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_565, totient_add_one_565]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_567, totient_add_one_567]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_569, totient_add_one_569]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_571, totient_add_one_571]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_573, totient_add_one_573]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_575, totient_add_one_575]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_577, totient_add_one_577]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_579, totient_add_one_579]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_581, totient_add_one_581]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_583, totient_add_one_583]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_585, totient_add_one_585]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_587, totient_add_one_587]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_589, totient_add_one_589]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_591, totient_add_one_591]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_593, totient_add_one_593]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_595, totient_add_one_595]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_597, totient_add_one_597]; norm_num
  · norm_num at hodd
  · rw [totient_sq_add_one_599, totient_add_one_599]; norm_num
  · norm_num at hodd

theorem h1_full : ∀ k p : ℕ, 300 < k → k ≤ 600 → 3 ≤ k → Odd k →
    (k ^ 2 + 1).totient = k * (k + 1).totient → ¬ (k + 1).Prime →
    3 ≤ (k + 1).primeFactors.card → 4 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 → p ∣ (k + 1).totient →
    p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) →
    (∃ s ∈ (k ^ 2 + 1).primeFactors, s % 4 = 1 ∧
      (k ^ 2 + 1).factorization s = 1) →
    ((k ^ 2 + 1) / ∏ s ∈ (k ^ 2 + 1).primeFactors, s) ∣ (k + 1).totient →
    64 ∣ (k + 1).totient → k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False := by
  intro k _p hlo hhi _hk hodd htot _h1 _h2 _h3 _h4 _h5 _h6 _h7 _h8
    _h9 _h10 _h11 _h12 _h13
  exact totient_ne hlo hhi hodd htot

#print axioms totient_ne
#print axioms h1_full
#print axioms totient_sq_add_one_301
#print axioms totient_add_one_599

end OeisA67720H1
