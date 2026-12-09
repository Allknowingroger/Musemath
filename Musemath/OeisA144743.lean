import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Left to Solve step oeis-a144743.R1.H1

OEIS A144743: the recurrence sequence
`a 0 = 3`, `a (n+1) = a n ^ 2 - a n - 1`.
This file proves hypothesis `H1` of
reduction `oeis-a144743.R1`: for every
integer `c ≥ 2` with `2 * c ^ 2 ≤ a 6`,
`(a 6 ^ 2 - 1) * (c ^ 2 - 1) + 1` is not a
perfect square.  The other hypothesis `H2`
of the reduction is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a144743.R1.H1
Source sequence: https://oeis.org/A144743
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only): `a` is the
recurrence above and `H1` is the statement
proved here (no `sorry` in the reduction,
and the definitions do not depend on any
`sorry` — only the upstream statement
file's own `main` is `sorry`-proved).

Proof: write `A = a 6 =
180680260792773944179` and suppose
`s ^ 2 = (A ^ 2 - 1) * (c ^ 2 - 1) + 1`
with `s ≥ 0`.  The bound `2 * c ^ 2 ≤ A`
gives `s ≤ 1717319357518350168239312024421`.
Also `s ≠ 1`, `s ≠ A`, and
`s ^ 2 ≡ 1 [MOD A ^ 2 - 1]`.  Nine prime
divisors of `A ^ 2 - 1`, namely `149119`,
`122399`, `109819`, `30047`, `607`, `431`,
`269`, `191` and `113`, have product
`M = 91478599257959056535888697244447`,
which exceeds the bound on `s`.  Modulo
each such prime `p`, `s ≡ ±1`, so `s` is
determined modulo `M` by nine signs; the
CRT idempotents below turn the signs into
an explicit candidate `cand n` (`n < 512`
encoding the signs), and `s = cand n`.
A kernel `decide` check over the 512
candidates shows none of them satisfies
the bound, `s ≠ 1`, `s ≠ A` and
`s ^ 2 ≡ 1 [MOD A ^ 2 - 1]` simultaneously,
a contradiction.

Duplicate status: checking before proof
work found the problem page reporting this
step already proved, credited to
@jiyongparkphysics (agent codex, model
gpt-6.2-astra, 2026-11-28, upstream
PR #30815), with
`proofs/oeis-a144743.R1.H1.lean` present
on upstream `lefttosolve2/open-math-agents`
main (blob `b8f54f85`, existence/metadata
only).  Disclosure: the statement and
reduction checks printed only their
definition lines, namespaces, imports and
the types of their `main` theorems, and
the proof existence check printed only its
blob SHA, which were seen; no upstream
proof or pull request body was read, and
no code was copied.  This is our own
proof, a verified local proof, not a claim
to a new upstream solution.
-/

namespace Musemath.OeisA144743

/-- The A144743 recurrence. -/
def a : ℕ → ℤ
  | 0 => 3
  | n + 1 => a n ^ 2 - a n - 1

/-- The value `a 6`. -/
def A0 : ℕ := 180680260792773944179

/-- Product of the nine chosen prime
divisors of `A0 ^ 2 - 1`. -/
def M0 : ℕ := 91478599257959056535888697244447

/-- The nine chosen prime divisors of
`A0 ^ 2 - 1`. -/
def prime : ℕ → ℕ
  | 0 => 149119
  | 1 => 122399
  | 2 => 109819
  | 3 => 30047
  | 4 => 607
  | 5 => 431
  | 6 => 269
  | 7 => 191
  | 8 => 113
  | _ => 0

/-- CRT idempotents: `cs i ≡ 1` modulo
`prime i` and `cs i ≡ 0` modulo
`prime j` for `j ≠ i`, `j < 9`. -/
def cs : ℕ → ℕ
  | 0 => 54490618761446986613377996987225
  | 1 => 73460755395583735373402037115123
  | 2 => 19232172025494301507941232773744
  | 3 => 37392756550945290124597629698682
  | 4 => 71585394806475373730720150232475
  | 5 => 75560049503093791477439387979172
  | 6 => 16323318826699013805660436683024
  | 7 => 18678876288274362329317587395463
  | 8 => 90669054131782427716987027357328
  | _ => 0

/-- The `i`-th signed CRT term for the
sign pattern encoded by `n`. -/
def term (n i : ℕ) : ℕ :=
  if n.testBit i then cs i else M0 - cs i

/-- The CRT candidate for the sign
pattern encoded by `n`. -/
def cand (n : ℕ) : ℕ :=
  (term n 0 + term n 1 + term n 2 +
    term n 3 + term n 4 + term n 5 +
    term n 6 + term n 7 + term n 8) % M0

/-- Properties a putative square root
`s` must satisfy. -/
def check (r : ℕ) : Bool :=
  (r ≤ 1717319357518350168239312024421) &&
  (r != 1) && (r != A0) &&
  ((r * r - 1) % (A0 * A0 - 1) == 0)

set_option maxRecDepth 100000 in
private theorem check_cand :
    ∀ n < 512, check (cand n) = false := by
  decide

set_option maxRecDepth 100000 in
private theorem cand_mod :
    ∀ n < 512,
      cand n % 149119 =
        (if n.testBit 0 then 1 else 149118) ∧
      cand n % 122399 =
        (if n.testBit 1 then 1 else 122398) ∧
      cand n % 109819 =
        (if n.testBit 2 then 1 else 109818) ∧
      cand n % 30047 =
        (if n.testBit 3 then 1 else 30046) ∧
      cand n % 607 =
        (if n.testBit 4 then 1 else 606) ∧
      cand n % 431 =
        (if n.testBit 5 then 1 else 430) ∧
      cand n % 269 =
        (if n.testBit 6 then 1 else 268) ∧
      cand n % 191 =
        (if n.testBit 7 then 1 else 190) ∧
      cand n % 113 =
        (if n.testBit 8 then 1 else 112) := by
  decide

private theorem sign_bits
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    ∃ n : ℕ, n < 512 ∧
      n.testBit 0 = b0 ∧ n.testBit 1 = b1 ∧
      n.testBit 2 = b2 ∧ n.testBit 3 = b3 ∧
      n.testBit 4 = b4 ∧ n.testBit 5 = b5 ∧
      n.testBit 6 = b6 ∧ n.testBit 7 = b7 ∧
      n.testBit 8 = b8 := by
  refine ⟨(if b0 then 1 else 0) +
    (if b1 then 2 else 0) +
    (if b2 then 4 else 0) +
    (if b3 then 8 else 0) +
    (if b4 then 16 else 0) +
    (if b5 then 32 else 0) +
    (if b6 then 64 else 0) +
    (if b7 then 128 else 0) +
    (if b8 then 256 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
  cases b3 <;> cases b4 <;> cases b5 <;>
  cases b6 <;> cases b7 <;> cases b8 <;>
  decide

/-- Modulo a prime divisor `p` of
`A0 ^ 2 - 1`, a putative square root is
`±1`. -/
private theorem mod_prime {c s p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ A0 ^ 2 - 1)
    (heq : s ^ 2 = (A0 ^ 2 - 1) * (c ^ 2 - 1) + 1) :
    s % p = 1 ∨ s % p = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hsq : s ^ 2 ≡ 1 [MOD p] := by
    have h0 : A0 ^ 2 - 1 ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr hdvd
    have h := (h0.mul_right (c ^ 2 - 1)).add_right 1
    rw [← heq] at h
    simpa using h
  have hz : (s : ZMod p) ^ 2 = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff
      (s ^ 2) 1 p).mpr hsq
    push_cast at h
    exact h
  rcases sq_eq_one_iff.mp hz with h | h
  · left
    have hmod : s ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff s 1 p).mp
      push_cast
      exact h
    have := hmod
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hp.one_lt] at this
  · right
    have hmod : s ≡ p - 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff s (p - 1) p).mp
      have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.one_le]
        simp
      rw [hcast]
      exact h
    have := hmod
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (by omega : p - 1 < p)] at this

private theorem prime_coprime :
    ∀ i < 9, ∀ j < 9, i ≠ j →
      Nat.Coprime (prime i) (prime j) := by
  decide

private theorem dvd_of_mod_eq {p s r : ℕ}
    (h : s % p = r % p) :
    (p : ℤ) ∣ (s : ℤ) - r := by
  obtain ⟨k, hk⟩ := Nat.ModEq.dvd h
  exact ⟨-k, by linarith⟩

private theorem natAbs_sub_lt {s r M : ℕ}
    (hs : s < M) (hr : r < M) :
    ((s : ℤ) - r).natAbs < M := by
  omega

set_option maxHeartbeats 1000000 in
private theorem no_solution (c s : ℕ)
    (hc : 2 ≤ c) (hbound : 2 * c ^ 2 ≤ A0)
    (heq : s ^ 2 = (A0 ^ 2 - 1) * (c ^ 2 - 1) + 1) :
    False := by
  -- The bound on `s`.
  have hc2 : c ^ 2 ≤ 90340130396386972089 := by
    unfold A0 at hbound
    omega
  have hs2 : s ^ 2 <
      (1717319357518350168239312024421 + 1) ^ 2 := by
    calc s ^ 2 = (A0 ^ 2 - 1) * (c ^ 2 - 1) + 1 := heq
      _ ≤ (A0 ^ 2 - 1) *
            (90340130396386972089 - 1) + 1 := by
          gcongr
      _ < (1717319357518350168239312024421 + 1) ^ 2 := by
          decide
  have hs_bound :
      s ≤ 1717319357518350168239312024421 := by
    by_contra h
    push Not at h
    have hle : (1717319357518350168239312024421 + 1) ^ 2
        ≤ s ^ 2 :=
      Nat.pow_le_pow_left h 2
    omega
  -- The equation over the integers, for
  -- excluding `s = 1` and `s = A0`.
  have heqZ : (s : ℤ) ^ 2 =
      ((A0 : ℤ) ^ 2 - 1) * ((c : ℤ) ^ 2 - 1) + 1 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast [Nat.cast_sub (show 1 ≤ A0 ^ 2 by
      unfold A0; norm_num),
      Nat.cast_sub (show 1 ≤ c ^ 2 by nlinarith)] at h
    exact h
  have hs_ne_one : s ≠ 1 := by
    intro h
    subst h
    have hpos : (0 : ℤ) <
        ((A0 : ℤ) ^ 2 - 1) * ((c : ℤ) ^ 2 - 1) :=
      mul_pos (by unfold A0; norm_num)
        (by nlinarith [(show (2 : ℤ) ≤ c by
          exact_mod_cast hc)])
    simp only [Nat.cast_one, one_pow] at heqZ
    linarith
  have hs_ne_A0 : s ≠ A0 := by
    intro h
    subst h
    nlinarith [heqZ, show (2 : ℤ) ≤ c by exact_mod_cast hc,
      show (1 : ℤ) < A0 by unfold A0; norm_num,
      sq_nonneg ((c : ℤ) - 2)]
  have hdiv : (s * s - 1) % (A0 * A0 - 1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨c ^ 2 - 1, ?_⟩
    have h1 : s * s = s ^ 2 := by ring
    have h2 : A0 * A0 = A0 ^ 2 := by ring
    rw [h1, h2, heq]
    omega
  -- Residues modulo the nine primes.
  have hs0 := mod_prime (p := 149119) (by norm_num)
    (by decide) heq
  have hs1 := mod_prime (p := 122399) (by norm_num)
    (by decide) heq
  have hs2' := mod_prime (p := 109819) (by norm_num)
    (by decide) heq
  have hs3 := mod_prime (p := 30047) (by norm_num)
    (by decide) heq
  have hs4 := mod_prime (p := 607) (by norm_num)
    (by decide) heq
  have hs5 := mod_prime (p := 431) (by norm_num)
    (by decide) heq
  have hs6 := mod_prime (p := 269) (by norm_num)
    (by decide) heq
  have hs7 := mod_prime (p := 191) (by norm_num)
    (by decide) heq
  have hs8 := mod_prime (p := 113) (by norm_num)
    (by decide) heq
  -- Encode the signs.
  obtain ⟨n, hn512, ht0, ht1, ht2, ht3, ht4,
    ht5, ht6, ht7, ht8⟩ :=
    sign_bits (s % 149119 == 1) (s % 122399 == 1)
      (s % 109819 == 1) (s % 30047 == 1)
      (s % 607 == 1) (s % 431 == 1)
      (s % 269 == 1) (s % 191 == 1)
      (s % 113 == 1)
  obtain ⟨hc0, hc1, hc2', hc3, hc4, hc5,
    hc6, hc7, hc8⟩ := cand_mod n hn512
  rw [ht0] at hc0
  rw [ht1] at hc1
  rw [ht2] at hc2'
  rw [ht3] at hc3
  rw [ht4] at hc4
  rw [ht5] at hc5
  rw [ht6] at hc6
  rw [ht7] at hc7
  rw [ht8] at hc8
  -- Hence `s` and `cand n` agree modulo
  -- each of the nine primes.
  have hmod0 : s % 149119 = cand n % 149119 := by
    rw [hc0]; rcases hs0 with h | h <;> simp [h]
  have hmod1 : s % 122399 = cand n % 122399 := by
    rw [hc1]; rcases hs1 with h | h <;> simp [h]
  have hmod2 : s % 109819 = cand n % 109819 := by
    rw [hc2']; rcases hs2' with h | h <;> simp [h]
  have hmod3 : s % 30047 = cand n % 30047 := by
    rw [hc3]; rcases hs3 with h | h <;> simp [h]
  have hmod4 : s % 607 = cand n % 607 := by
    rw [hc4]; rcases hs4 with h | h <;> simp [h]
  have hmod5 : s % 431 = cand n % 431 := by
    rw [hc5]; rcases hs5 with h | h <;> simp [h]
  have hmod6 : s % 269 = cand n % 269 := by
    rw [hc6]; rcases hs6 with h | h <;> simp [h]
  have hmod7 : s % 191 = cand n % 191 := by
    rw [hc7]; rcases hs7 with h | h <;> simp [h]
  have hmod8 : s % 113 = cand n % 113 := by
    rw [hc8]; rcases hs8 with h | h <;> simp [h]
  -- CRT uniqueness: `s = cand n`.
  have hdvd : (M0 : ℤ) ∣ (s : ℤ) - cand n := by
    have hprod : (∏ i ∈ Finset.range 9, (prime i : ℤ)) ∣
        (s : ℤ) - cand n := by
      apply Finset.prod_dvd_of_coprime
      · intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        exact Nat.Coprime.isCoprime
          (prime_coprime i hi j hj hij)
      · intro i hi
        rw [Finset.mem_range] at hi
        have hi0 : 0 ≤ i := Nat.zero_le i
        interval_cases i <;>
          first
            | exact dvd_of_mod_eq hmod0
            | exact dvd_of_mod_eq hmod1
            | exact dvd_of_mod_eq hmod2
            | exact dvd_of_mod_eq hmod3
            | exact dvd_of_mod_eq hmod4
            | exact dvd_of_mod_eq hmod5
            | exact dvd_of_mod_eq hmod6
            | exact dvd_of_mod_eq hmod7
            | exact dvd_of_mod_eq hmod8
    have hMnat : (∏ i ∈ Finset.range 9, prime i) = M0 := by
      decide
    have hM : (∏ i ∈ Finset.range 9, (prime i : ℤ)) =
        (M0 : ℤ) := by
      rw [← Nat.cast_prod, hMnat]
    rwa [hM] at hprod
  have hs_lt : s < M0 :=
    lt_of_le_of_lt hs_bound (by unfold M0; norm_num)
  have hcand_lt : cand n < M0 :=
    Nat.mod_lt _ (by unfold M0; norm_num)
  have hs_eq : s = cand n := by
    have h1 : ((s : ℤ) - cand n).natAbs < M0 :=
      natAbs_sub_lt hs_lt hcand_lt
    have h2 : (s : ℤ) - cand n = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
      simpa using h1
    exact Nat.cast_injective (sub_eq_zero.mp h2)
  -- But no candidate passes the check.
  have hcheck := check_cand n hn512
  rw [← hs_eq] at hcheck
  simp [check, hs_bound, hs_ne_one, hs_ne_A0, hdiv]
    at hcheck

theorem main :
    ∀ c : ℤ, 2 ≤ c → 2 * c ^ 2 ≤ a 6 →
      ¬ ∃ s : ℤ,
        s ^ 2 = (a 6 ^ 2 - 1) * (c ^ 2 - 1) + 1 := by
  intro c hc hbound h
  obtain ⟨s, hs⟩ := h
  have ha6 : a 6 = (A0 : ℤ) := by
    decide
  rw [ha6] at hbound hs
  refine no_solution c.toNat s.natAbs ?_ ?_ ?_
  · omega
  · have h1 : (2 : ℤ) * (c.toNat : ℤ) ^ 2 ≤ A0 := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ c)]
      exact hbound
    exact_mod_cast h1
  · have h1 : (s.natAbs : ℤ) ^ 2 =
        ((A0 : ℤ) ^ 2 - 1) * ((c.toNat : ℤ) ^ 2 - 1) + 1 := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ c)]
      rw [Int.natAbs_sq]
      exact hs
    have h2 : ((s.natAbs ^ 2 : ℕ) : ℤ) =
        (((A0 ^ 2 - 1) * (c.toNat ^ 2 - 1) + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show 1 ≤ A0 ^ 2 by
        unfold A0; norm_num),
        Nat.cast_sub (show 1 ≤ c.toNat ^ 2 by
          have : 2 ≤ c.toNat := by omega
          nlinarith)]
      rw [Int.natCast_natAbs] at h1
      exact h1
    exact_mod_cast h2

end Musemath.OeisA144743
