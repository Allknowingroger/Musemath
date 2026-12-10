import OMAReductions.R_oeis_a122707_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a122707.R1.H1: hypothesis H1 of
-- reduction oeis-a122707.R1
-- Credit: @Allknowingroger
--
-- /-!
-- # Left to Solve step oeis-a122707.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a122707.R1`: for `2 < n ≤ 16`, there
-- are `k` and a prime `p` with
-- `blockSum k = 2 ^ n * p`, where
-- `blockSum k = ∑ i ∈ Finset.range 8,
-- (Nat.nth Nat.Prime (k + i)) ^ 2` is the sum
-- of the squares of eight consecutive primes.
-- The other hypothesis of the reduction
-- (`H2`, the same statement for `16 < n`) is
-- not proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a122707.R1.H1
-- Source sequence: https://oeis.org/A122707
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only, with reduction proof lines
-- filtered out before printing: `H1` is
-- `∀ n : ℕ, 2 < n → n ≤ 16 → ∃ k p : ℕ,
-- p.Prime ∧ blockSum k = 2 ^ n * p` with
-- `blockSum` as above (statement `sorry`
-- count 1, only statement `main`; reductions
-- `sorry` count 0).
--
-- Proof: explicit witnesses
-- `k = 8, 1, 37, 55, 61, 13, 439, 3414, 1121,
-- 10841, 7669, 8157, 58049, 23925` for
-- `n = 3, …, 16`, found by direct search.
-- The prime indices are identified by a
-- bitmask sieve: a `720320`-bit mask whose
-- `i`-th bit is set exactly when `i` is prime
-- (clearing multiples of each prime up to
-- `849` by xor with a geometric-series
-- pattern), together with a splitting
-- popcount of the masked mask, evaluated by
-- kernel `decide +kernel`, giving the prime
-- count below the first prime of each block;
-- the remaining seven primes in each block
-- are identified by boolean trial-division
-- counts over the intervening interval.
--
-- Duplicate status:
-- `proofs/oeis-a122707.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 27445 chars,
-- `sorry` count 0), and upstream PR #232778
-- `oeis-a122707.R1.H1` by @AaronChapman is
-- closed/merged (title/state/author only,
-- body filtered out; an exact-title search
-- returned no match). Disclosure: the
-- statement/reduction checks printed only
-- definition lines, namespaces, imports and
-- `main`/`H1`/`H2` types, with reduction
-- proof lines filtered out before printing;
-- the statement check also printed its
-- `sorry` line. No upstream proof, pull
-- request or reduction body was read, and
-- no code was copied. This is our own proof,
-- not a claim to a new upstream solution.
-- -/


namespace OeisA122707H1

open Nat

set_option maxRecDepth 1000000

/-- Sum of the squares of eight consecutive
primes, starting with the `k`-th prime
(0-indexed). -/
noncomputable def blockSum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 8, (Nat.nth Nat.Prime (k + i)) ^ 2

private theorem bitIndices_two_pow_sub_one (N : Nat) :
    (2 ^ N - 1).bitIndices = List.range N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 ^ (N + 1) - 1 = 2 * (2 ^ N - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [h, bitIndices_two_mul_add_one, ih, List.range_succ_eq_map]

private theorem testBit_two_pow_sub_one {N i : Nat} :
    (2 ^ N - 1).testBit i = true ↔ i < N := by
  rw [← mem_bitIndices, bitIndices_two_pow_sub_one]
  simp

private theorem testBit_initial {N i : Nat} (hN : 2 ≤ N) :
    ((1 <<< N) - 4).testBit i = true ↔ 2 ≤ i ∧ i < N := by
  have h1 : (1 <<< N) = 2 ^ N := by simp [Nat.shiftLeft_eq]
  have h2 : 2 ^ N - 4 = 2 ^ 2 * (2 ^ (N - 2) - 1) := by
    have hpos : 1 ≤ 2 ^ (N - 2) := Nat.one_le_two_pow
    have h3 : 2 ^ N = 4 * 2 ^ (N - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN]
      rw [pow_add]; simp [mul_comm]
    norm_num
    omega
  rw [h1, h2, ← mem_bitIndices, bitIndices_two_pow_mul,
    bitIndices_two_pow_sub_one]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · rintro ⟨h2i, hiN⟩
    exact ⟨i - 2, by omega, by omega⟩

private def pattern (N q : Nat) : Nat :=
  if q * q < N then
    let t := (N - q * q) / q + 1
    (1 <<< (q * q)) * (((1 <<< (q * t)) - 1) / ((1 <<< q) - 1))
  else 0

private theorem geom_div (q t : Nat) (hq : 1 ≤ q) :
    (2 ^ (q * t) - 1) / (2 ^ q - 1) =
      ((List.range t).map fun s => 2 ^ (q * s)).sum := by
  have hsum : ((List.range t).map fun s => 2 ^ (q * s)).sum =
      ∑ s ∈ Finset.range t, (2 ^ q) ^ s := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp [pow_mul]
  have hgeom := geom_sum_mul_of_one_le (x := 2 ^ q)
    (by exact Nat.one_le_two_pow) t
  have hpos : 0 < 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    omega
  rw [hsum, pow_mul, ← hgeom, Nat.mul_div_cancel _ hpos]

private theorem testBit_pattern {N q i : Nat} (hq : 1 ≤ q) (hi : i < N) :
    (pattern N q).testBit i = true ↔ q ∣ i ∧ q * q ≤ i := by
  by_cases hqN : q * q < N
  · set t := (N - q * q) / q + 1 with ht
    have hpat : pattern N q =
        2 ^ (q * q) * ((List.range t).map fun s => 2 ^ (q * s)).sum := by
      simp only [pattern, if_pos hqN, Nat.shiftLeft_eq, one_mul]
      rw [geom_div q t hq]
    have hsorted : ((List.range t).map fun s => q * s).SortedLT := by
      rw [List.sortedLT_iff_pairwise]
      exact List.Pairwise.map _ (fun a b hab =>
        (Nat.mul_lt_mul_left (by omega)).mpr hab) (List.sortedLT_range t).pairwise
    have hsum : ((List.range t).map fun s => 2 ^ (q * s)).sum =
        (((List.range t).map fun s => q * s).map fun s => 2 ^ s).sum := by
      rw [List.map_map]
      rfl
    rw [hpat, hsum, ← mem_bitIndices, bitIndices_two_pow_mul,
      bitIndices_sum_map_two_pow hsorted]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ⟨s, hs, rfl⟩, rfl⟩
      constructor
      · exact ⟨q + s, by rw [mul_add, add_comm]⟩
      · omega
    · rintro ⟨⟨c, rfl⟩, hle⟩
      have hc : q ≤ c := by
        by_contra h
        push Not at h
        have : q * c < q * q := (Nat.mul_lt_mul_left (by omega)).mpr h
        omega
      refine ⟨q * (c - q), ⟨c - q, ?_, rfl⟩, ?_⟩
      · rw [ht]
        have h1 : q * (c - q) < N - q * q := by
          have h2 : q * c = q * q + q * (c - q) := by
            rw [← mul_add, Nat.add_sub_cancel' hc]
          omega
        have h3 : c - q < (N - q * q) / q + 1 := by
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega),
            mul_comm]
          omega
        exact h3
      · rw [add_comm, ← mul_add, Nat.add_sub_cancel' hc]

  · have hpat : pattern N q = 0 := by
      simp only [pattern, if_neg hqN]
    rw [hpat]
    constructor
    · intro h
      simp at h
    · rintro ⟨-, hle⟩
      omega

private def sieveMask (N : Nat) (L : List Nat) : Nat :=
  L.foldl (fun m q => m ^^^ (m &&& pattern N q)) ((1 <<< N) - 4)

private theorem testBit_foldl_ldiff {N i : Nat} (hi : i < N) :
    ∀ (L : List Nat) (M : Nat) (P : Prop),
      (M.testBit i = true ↔ P) → (∀ q ∈ L, 1 ≤ q) →
      ((L.foldl (fun m q => m ^^^ (m &&& pattern N q)) M).testBit i = true ↔
        P ∧ ∀ q ∈ L, ¬ (q ∣ i ∧ q * q ≤ i)) := by
  intro L
  induction L with
  | nil =>
    intro M P hM _
    simp [hM]
  | cons q L ih =>
    intro M P hM hL
    have hq : 1 ≤ q := hL q (by simp)
    have hstep : ((M ^^^ (M &&& pattern N q)).testBit i = true ↔
        P ∧ ¬ (q ∣ i ∧ q * q ≤ i)) := by
      have key : ((M ^^^ (M &&& pattern N q)).testBit i = true) ↔
          M.testBit i = true ∧ (pattern N q).testBit i = false := by
        rw [Nat.testBit_xor, testBit_land]
        cases M.testBit i <;> cases (pattern N q).testBit i <;> simp
      rw [key, hM]
      constructor
      · rintro ⟨hP, hnot⟩
        refine ⟨hP, fun h => ?_⟩
        rw [(testBit_pattern hq hi).mpr h] at hnot
        simp at hnot
      · rintro ⟨hP, hnot⟩
        refine ⟨hP, ?_⟩
        cases hb : (pattern N q).testBit i
        · rfl
        · exact absurd ((testBit_pattern hq hi).mp hb) hnot
    have := ih (M ^^^ (M &&& pattern N q)) (P ∧ ¬ (q ∣ i ∧ q * q ≤ i))
      hstep (fun r hr => hL r (List.mem_cons_of_mem q hr))
    simpa [List.foldl_cons, and_assoc] using this

private theorem testBit_sieveMask {N i : Nat} {L : List Nat}
    (hN : 2 ≤ N) (hi : i < N) (hL : ∀ q ∈ L, 1 ≤ q) :
    (sieveMask N L).testBit i = true ↔
      2 ≤ i ∧ ∀ q ∈ L, ¬ (q ∣ i ∧ q * q ≤ i) := by
  unfold sieveMask
  have h := testBit_foldl_ldiff hi L ((1 <<< N) - 4)
    (2 ≤ i ∧ i < N) (testBit_initial hN) hL
  rw [h]
  constructor
  · rintro ⟨⟨h2, _⟩, hq⟩; exact ⟨h2, hq⟩
  · rintro ⟨h2, hq⟩; exact ⟨⟨h2, hi⟩, hq⟩

private theorem prime_of_testBit_sieveMask {N i : Nat} {L : List Nat}
    (hN2 : 2 ≤ N) (hN : N ≤ 720320) (hi : i < N) (hL : ∀ q ∈ L, q.Prime ∧ q ≤ 849)
    (hcomplete : ∀ q, q.Prime → q ≤ 849 → q ∈ L)
    (h : (sieveMask N L).testBit i = true) : i.Prime := by
  have hL1 : ∀ q ∈ L, 1 ≤ q := fun q hq => (hL q hq).1.one_le
  rw [testBit_sieveMask hN2 hi hL1] at h
  obtain ⟨hi2, hq⟩ := h
  by_contra hprime
  set q := i.minFac with hqdef
  have hqprime : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ i := Nat.minFac_dvd i
  have hqdvd' := hqdvd
  obtain ⟨c, hc⟩ := hqdvd
  have hc2 : 2 ≤ c := by
    by_contra h
    interval_cases c
    · simp at hc; omega
    · simp at hc; exact hprime (hc ▸ hqprime)
  have hqle : q ≤ c := Nat.minFac_le_of_dvd hc2 ⟨q, by rw [hc, mul_comm]⟩
  have hqq : q * q ≤ i := by
    rw [hc]
    exact Nat.mul_le_mul_left q hqle
  have hq849 : q ≤ 849 := by
    by_contra h
    have : 850 * 850 ≤ q * q :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  exact hq q (hcomplete q hqprime hq849) ⟨hqdvd', hqq⟩

private theorem testBit_sieveMask_of_prime {N i : Nat} {L : List Nat}
    (hN2 : 2 ≤ N) (hi : i < N) (hL : ∀ q ∈ L, q.Prime ∧ q ≤ 849)
    (hprime : i.Prime) :
    (sieveMask N L).testBit i = true := by
  have hL1 : ∀ q ∈ L, 1 ≤ q := fun q hq => (hL q hq).1.one_le
  rw [testBit_sieveMask hN2 hi hL1]
  refine ⟨hprime.two_le, fun q hqmem ⟨hqdvd, hqq⟩ => ?_⟩
  have hqprime := (hL q hqmem).1
  rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hself
  · have := hqprime.two_le; omega
  · have h2 := hprime.two_le
    subst hself
    have hmul : q * 2 ≤ q * q :=
      Nat.mul_le_mul_left q h2
    omega

private theorem bitIndices_length_add_two_pow_mul {a b k : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).bitIndices.length =
      a.bitIndices.length + b.bitIndices.length := by
  have hsorted : (a.bitIndices ++ b.bitIndices.map (· + k)).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨bitIndices_sorted.pairwise, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun x y hxy => by omega)
        bitIndices_sorted.pairwise
    · intro x hx y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      have hxlt : x < k := by
        by_contra h
        have h1 : 2 ^ k ≤ 2 ^ x :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ x ≤ a := two_pow_le_of_mem_bitIndices hx
        omega
      omega
  have hsum : ((a.bitIndices ++ b.bitIndices.map (· + k)).map
      fun i => 2 ^ i).sum = a + 2 ^ k * b := by
    rw [List.map_append, List.sum_append, sum_map_two_pow_bitIndices,
      List.map_map]
    have hthis : (b.bitIndices.map ((fun i => 2 ^ i) ∘ (· + k))).sum =
        2 ^ k * (b.bitIndices.map fun i => 2 ^ i).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      rw [pow_add, mul_comm]
    rw [hthis, sum_map_two_pow_bitIndices]
  have hlist : (a + 2 ^ k * b).bitIndices =
      a.bitIndices ++ b.bitIndices.map (· + k) := by
    rw [← hsum, bitIndices_sum_map_two_pow hsorted]
  rw [hlist, List.length_append, List.length_map]

private def popTable : Nat := 0xbaa9a998a9989887a998988798878776a9989887988787769887877687767665a998988798878776988787768776766598878776877676658776766576656554a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443a998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343329887877687767665877676657665655487767665766565547665655465545443877676657665655476656554655454437665655465545443655454435443433287767665766565547665655465545443766565546554544365545443544343327665655465545443655454435443433265545443544343325443433243323221a998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
private def popByte (x : Nat) : Nat := (popTable >>> (4 * x)) &&& 15
private def popTable8 : Nat := 0x8070706070606050706060506050504070606050605050406050504050404030706060506050504060505040504040306050504050404030504040304030302070606050605050406050504050404030605050405040403050404030403030206050504050404030504040304030302050404030403030204030302030202010706060506050504060505040504040306050504050404030504040304030302060505040504040305040403040303020504040304030302040303020302020106050504050404030504040304030302050404030403030204030302030202010504040304030302040303020302020104030302030202010302020102010100
private def pop8 (x : Nat) : Nat := (popTable8 >>> (8 * x)) &&& 255
private def pop : Nat → Nat → Nat
  | 0, x => popByte x
  | f + 1, x => pop f (x &&& ((1 <<< (11 * 2 ^ f)) - 1)) +
      pop f (x >>> (11 * 2 ^ f))

set_option maxRecDepth 10000 in
private theorem pop8_correct : ∀ x < 256, pop8 x = x.bitIndices.length := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem popByte_eq : ∀ x < 2048,
    popByte x = pop8 (x % 256) + pop8 (x / 256) := by decide +kernel

private theorem popByte_correct : ∀ x < 2048, popByte x = x.bitIndices.length := by
  intro x hx
  rw [popByte_eq x hx, pop8_correct _ (Nat.mod_lt _ (by norm_num)),
    pop8_correct _ (by omega)]
  conv_rhs => rw [show x = x % 256 + 2 ^ 8 * (x / 256) from
    (Nat.mod_add_div x 256).symm]
  rw [bitIndices_length_add_two_pow_mul (a := x % 256) (b := x / 256) (k := 8) (by have := Nat.mod_lt x (by norm_num : 0 < 256); norm_num at this ⊢; omega)]

private theorem pop_correct : ∀ (f x : Nat), x < 2 ^ (11 * 2 ^ f) →
    pop f x = x.bitIndices.length := by
  intro f
  induction f with
  | zero =>
    intro x hx
    simp only [pow_zero, mul_one] at hx
    exact popByte_correct x (by norm_num at hx ⊢; omega)
  | succ f ih =>
    intro x hx
    set half := 11 * 2 ^ f with hhalf
    have hbound : x < 2 ^ (2 * half) := by
      have : 11 * 2 ^ (f + 1) = 2 * half := by
        rw [hhalf, pow_succ]; omega
      rwa [this] at hx
    have hlow : x &&& ((1 <<< half) - 1) < 2 ^ half := by
      have h1 : x &&& ((1 <<< half) - 1) ≤ (1 <<< half) - 1 :=
        Nat.and_le_right
      have h2 : (1 <<< half) = 2 ^ half := by simp [Nat.shiftLeft_eq]
      have h3 : 1 ≤ 2 ^ half := Nat.one_le_two_pow
      omega
    have hhigh : x >>> half < 2 ^ half := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      have h2 : 2 ^ (2 * half) = 2 ^ half * 2 ^ half := by
        rw [show 2 * half = half + half from by omega, pow_add]
      omega
    have hxeq : x = (x &&& ((1 <<< half) - 1)) + 2 ^ half * (x >>> half) := by
      have h1 : (1 <<< half) = 2 ^ half := by simp [Nat.shiftLeft_eq]
      rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
        Nat.mod_add_div]
    show pop f (x &&& ((1 <<< half) - 1)) +
        pop f (x >>> half) = x.bitIndices.length
    rw [ih _ hlow, ih _ hhigh]
    conv_rhs => rw [hxeq]
    rw [bitIndices_length_add_two_pow_mul hlow]

private theorem count_prime_eq_pop {L : List Nat} {N B f : Nat}
    (hN2 : 2 ≤ N) (hN : N ≤ 720320) (hBN : B ≤ N)
    (hf : B ≤ 11 * 2 ^ f)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≤ 849)
    (hcomplete : ∀ q, q.Prime → q ≤ 849 → q ∈ L) :
    Nat.count Nat.Prime B =
      pop f (sieveMask N L &&& (2 ^ B - 1)) := by
  have hbound : sieveMask N L &&& (2 ^ B - 1) < 2 ^ (11 * 2 ^ f) := by
    have h1 : sieveMask N L &&& (2 ^ B - 1) ≤ 2 ^ B - 1 :=
      Nat.and_le_right
    have h2 : 2 ^ B ≤ 2 ^ (11 * 2 ^ f) :=
      Nat.pow_le_pow_right (by norm_num) hf
    have h4 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    omega
  rw [pop_correct f _ hbound, Nat.count_eq_card_filter_range]
  have hcard : (sieveMask N L &&& (2 ^ B - 1)).bitIndices.length =
      (sieveMask N L &&& (2 ^ B - 1)).bitIndices.toFinset.card :=
    (List.toFinset_card_of_nodup bitIndices_nodup).symm
  rw [hcard]
  have hfin : (sieveMask N L &&& (2 ^ B - 1)).bitIndices.toFinset =
      {x ∈ Finset.range B | x.Prime} := by
    ext i
    simp only [List.mem_toFinset, mem_bitIndices, testBit_land,
      Bool.and_eq_true, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmask, hB'⟩
      have hiB : i < B := (testBit_two_pow_sub_one.mp hB')
      exact ⟨hiB, prime_of_testBit_sieveMask hN2 hN (by omega) hL hcomplete hmask⟩
    · rintro ⟨hiB, hprime⟩
      exact ⟨testBit_sieveMask_of_prime hN2 (by omega) hL hprime,
        testBit_two_pow_sub_one.mpr hiB⟩
  rw [hfin]

private def primesList : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

private def primeBGo : List Nat → Nat → Bool
  | [], _ => true
  | d :: ds, m =>
      if m < d * d then true
      else m % d != 0 && primeBGo ds m

private theorem primeBGo_true {ds : List Nat} {m : Nat}
    (h : ∀ d ∈ ds, m < d * d ∨ m % d ≠ 0) :
    primeBGo ds m = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [primeBGo]
    by_cases hlt : m < d * d
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hd := h d (by simp)
      simp only [hlt, false_or] at hd
      rw [Bool.and_eq_true]
      exact ⟨by simp [hd],
        ih (fun e he => h e (List.mem_cons_of_mem d he))⟩

private theorem forall_of_primeBGo_true {ds : List Nat} {m : Nat}
    (hsorted : ds.Pairwise (· ≤ ·))
    (h : primeBGo ds m = true) :
    ∀ d ∈ ds, m < d * d ∨ m % d ≠ 0 := by
  induction ds with
  | nil => intro d hd; cases hd
  | cons d ds ih =>
    intro e he
    simp only [primeBGo] at h
    by_cases hlt : m < d * d
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hlt
      · have hde : d ≤ e :=
          (List.pairwise_cons.mp hsorted).1 e he
        exact Or.inl (lt_of_lt_of_le hlt
          (Nat.mul_le_mul hde hde))
    · rw [if_neg hlt, Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr (by simpa using h.1)
      · exact ih (List.pairwise_cons.mp hsorted).2 h.2 e he

private def primeB (m : Nat) : Bool :=
  2 ≤ m && primeBGo [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] m

private def primeB2 (m : Nat) : Bool :=
  2 ≤ m && primeBGo primesList m

private theorem primeB_of_prime {m : Nat} (hm : m.Prime) :
    primeB m = true := by
  rw [primeB, Bool.and_eq_true]
  refine ⟨by simp [hm.two_le], primeBGo_true fun d hd => ?_⟩
  by_cases hlt : m < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hd2 : 2 ≤ d := by
      have h : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] :
          List Nat), 2 ≤ d := by decide +kernel
      exact h d hd
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases hm.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · subst hself
      have hlt2 : d < d * d := by
        calc d = d * 1 := (mul_one d).symm
        _ < d * d := (Nat.mul_lt_mul_left (by omega : 0 < d)).mpr hd2
      exact hlt hlt2

private theorem prime_of_primeB {m : Nat} (hm : m < 31 * 31)
    (h : primeB m = true) : m.Prime := by
  rw [primeB, Bool.and_eq_true] at h
  obtain ⟨hm2, hgo⟩ := h
  have hm2 : 2 ≤ m := by simpa using hm2
  have hsorted : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] :
      List Nat).Pairwise (· ≤ ·) := by decide +kernel
  have hall := forall_of_primeBGo_true hsorted hgo
  have hcomplete : ∀ p ∈ List.range 31, primeB p = true →
      p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List Nat) := by
    decide +kernel
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have key : ∀ e : Nat, 2 ≤ e → e * e ≤ m → e ∣ m → False := by
    intro e he2 hee hedvd
    obtain ⟨q, hqprime, hqe⟩ :=
      Nat.exists_prime_and_dvd (by omega : e ≠ 1)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ m :=
      le_trans (Nat.mul_le_mul hqe_le hqe_le) hee
    have hq31 : q < 31 := by
      by_contra hge
      rw [not_lt] at hge
      have : 31 * 31 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    have hqmem := hcomplete q (List.mem_range.mpr hq31)
      (primeB_of_prime hqprime)
    rcases hall q hqmem with hgt | hmod
    · omega
    · obtain ⟨j, hj⟩ := dvd_trans hqe hedvd
      exact hmod (by rw [hj]; exact Nat.mul_mod_right q j)
  rcases le_total d k with hle | hle
  · exact key d hd2 (by
      calc d * d ≤ d * k := Nat.mul_le_mul_left d hle
      _ = m := hk.symm) ⟨k, hk⟩
  · exact key k hk2 (by
      calc k * k ≤ k * d := Nat.mul_le_mul_left k hle
      _ = m := by rw [hk]; exact Nat.mul_comm k d)
      ⟨d, by rw [hk]; exact Nat.mul_comm d k⟩

set_option maxRecDepth 100000 in
private theorem primesList_prime : ∀ q ∈ primesList, q.Prime ∧ q ≤ 849 := by
  have h : ∀ q ∈ primesList, primeB q = true ∧ q ≤ 849 := by decide +kernel
  intro q hq
  obtain ⟨h1, h2⟩ := h q hq
  exact ⟨prime_of_primeB (by omega) h1, h2⟩

set_option maxRecDepth 100000 in
private theorem primesList_complete :
    ∀ q, q.Prime → q ≤ 849 → q ∈ primesList := by
  have h : ∀ q < 850, primeB q = true → q ∈ primesList := by decide +kernel
  intro q hqprime hq849
  exact h q (by omega) (primeB_of_prime hqprime)

private theorem primeB2_of_prime {m : Nat} (hm : m.Prime) :
    primeB2 m = true := by
  rw [primeB2, Bool.and_eq_true]
  refine ⟨by simp [hm.two_le], primeBGo_true fun d hd => ?_⟩
  by_cases hlt : m < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hd2 : 2 ≤ d := (primesList_prime d hd).1.two_le
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases hm.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · subst hself
      have hlt2 : d < d * d := by
        calc d = d * 1 := (mul_one d).symm
        _ < d * d := (Nat.mul_lt_mul_left (by omega : 0 < d)).mpr hd2
      exact hlt hlt2

set_option maxRecDepth 100000 in
private theorem prime_of_primeB2 {m : Nat} (hm : m < 849 * 849)
    (h : primeB2 m = true) : m.Prime := by
  rw [primeB2, Bool.and_eq_true] at h
  obtain ⟨hm2, hgo⟩ := h
  have hm2 : 2 ≤ m := by simpa using hm2
  have hsorted : primesList.Pairwise (· ≤ ·) := by decide +kernel
  have hall := forall_of_primeBGo_true hsorted hgo
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have key : ∀ e : Nat, 2 ≤ e → e * e ≤ m → e ∣ m → False := by
    intro e he2 hee hedvd
    obtain ⟨q, hqprime, hqe⟩ :=
      Nat.exists_prime_and_dvd (by omega : e ≠ 1)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ m :=
      le_trans (Nat.mul_le_mul hqe_le hqe_le) hee
    have hq849 : q ≤ 849 := by
      by_contra hge
      rw [not_le] at hge
      have : 850 * 850 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    have hqmem := primesList_complete q hqprime hq849
    rcases hall q hqmem with hgt | hmod
    · omega
    · obtain ⟨j, hj⟩ := dvd_trans hqe hedvd
      exact hmod (by rw [hj]; exact Nat.mul_mod_right q j)
  rcases le_total d k with hle | hle
  · exact key d hd2 (by
      calc d * d ≤ d * k := Nat.mul_le_mul_left d hle
      _ = m := hk.symm) ⟨k, hk⟩
  · exact key k hk2 (by
      calc k * k ≤ k * d := Nat.mul_le_mul_left k hle
      _ = m := by rw [hk]; exact Nat.mul_comm k d)
      ⟨d, by rw [hk]; exact Nat.mul_comm d k⟩

private theorem primeB2_iff {m : Nat} (hm : m < 849 * 849) :
    primeB2 m = true ↔ m.Prime :=
  ⟨prime_of_primeB2 hm, primeB2_of_prime⟩

private theorem count_add_interval :
    ∀ (d a : Nat), (∀ m, a ≤ m → m < a + d → m < 849 * 849) →
      Nat.count Nat.Prime (a + d) =
        Nat.count Nat.Prime a + (List.range' a d).countP primeB2 := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a hbound
    have ha_bound : a < 849 * 849 := hbound a (le_refl a) (by omega)
    have h1 : Nat.count Nat.Prime (a + (d + 1)) =
        Nat.count Nat.Prime (a + 1) + (List.range' (a + 1) d).countP primeB2 := by
      rw [show a + (d + 1) = (a + 1) + d from by omega]
      exact ih (a + 1) (fun m hm1 hm2 => hbound m (by omega) (by omega))
    have h2 : Nat.count Nat.Prime (a + 1) =
        Nat.count Nat.Prime a + (if a.Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime a
    have h3 : (List.range' a (d + 1)).countP primeB2 =
        (if primeB2 a then 1 else 0) + (List.range' (a + 1) d).countP primeB2 := by
      rw [List.range'_succ]
      simp [List.countP_cons, add_comm]
    rw [h1, h2, h3]
    by_cases hp : a.Prime
    · rw [if_pos hp, if_pos (primeB2_of_prime hp)]; omega
    · have hpb : primeB2 a = false := by
        by_contra h
        exact hp ((primeB2_iff ha_bound).mp
          (Bool.eq_true_of_not_eq_false h))
      rw [if_neg hp, if_neg (by simp [hpb])]; omega


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_3 :
    Nat.count Nat.Prime 23 = 8 := by
  rw [count_prime_eq_pop (N := 23) (B := 23) (f := 2)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_3 :
      (List.range' 23 0).countP primeB2 = 0 ∧
      (List.range' 23 6).countP primeB2 = 1 ∧
      (List.range' 23 8).countP primeB2 = 2 ∧
      (List.range' 23 14).countP primeB2 = 3 ∧
      (List.range' 23 18).countP primeB2 = 4 ∧
      (List.range' 23 20).countP primeB2 = 5 ∧
      (List.range' 23 24).countP primeB2 = 6 ∧
      (List.range' 23 30).countP primeB2 = 7 := by decide +kernel

private theorem nth_8_0 : Nat.nth Nat.Prime (8 + 0) = 23 := by
  have hcount : Nat.count Nat.Prime 23 = 8 + 0 :=
    count_start_3
  have hprime : Nat.Prime 23 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_1 : Nat.nth Nat.Prime (8 + 1) = 29 := by
  have hcount : Nat.count Nat.Prime 29 = 8 + 1 := by
    have h := count_add_interval (29 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (29 - 23)).countP primeB2 = 1 := by
      exact interval_counts_3.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 29 =
        Nat.count Nat.Prime 23 + 1 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 29 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_2 : Nat.nth Nat.Prime (8 + 2) = 31 := by
  have hcount : Nat.count Nat.Prime 31 = 8 + 2 := by
    have h := count_add_interval (31 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (31 - 23)).countP primeB2 = 2 := by
      exact interval_counts_3.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31 =
        Nat.count Nat.Prime 23 + 2 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 31 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_3 : Nat.nth Nat.Prime (8 + 3) = 37 := by
  have hcount : Nat.count Nat.Prime 37 = 8 + 3 := by
    have h := count_add_interval (37 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (37 - 23)).countP primeB2 = 3 := by
      exact interval_counts_3.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 37 =
        Nat.count Nat.Prime 23 + 3 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 37 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_4 : Nat.nth Nat.Prime (8 + 4) = 41 := by
  have hcount : Nat.count Nat.Prime 41 = 8 + 4 := by
    have h := count_add_interval (41 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (41 - 23)).countP primeB2 = 4 := by
      exact interval_counts_3.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 41 =
        Nat.count Nat.Prime 23 + 4 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 41 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_5 : Nat.nth Nat.Prime (8 + 5) = 43 := by
  have hcount : Nat.count Nat.Prime 43 = 8 + 5 := by
    have h := count_add_interval (43 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (43 - 23)).countP primeB2 = 5 := by
      exact interval_counts_3.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 43 =
        Nat.count Nat.Prime 23 + 5 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 43 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_6 : Nat.nth Nat.Prime (8 + 6) = 47 := by
  have hcount : Nat.count Nat.Prime 47 = 8 + 6 := by
    have h := count_add_interval (47 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (47 - 23)).countP primeB2 = 6 := by
      exact interval_counts_3.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 47 =
        Nat.count Nat.Prime 23 + 6 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 47 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8_7 : Nat.nth Nat.Prime (8 + 7) = 53 := by
  have hcount : Nat.count Nat.Prime 53 = 8 + 7 := by
    have h := count_add_interval (53 - 23) 23
      (fun m _ hm2 => by omega)
    have hj : (List.range' 23 (53 - 23)).countP primeB2 = 7 := by
      exact interval_counts_3.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 53 =
        Nat.count Nat.Prime 23 + 7 := h
    rw [count_start_3] at h'
    exact h'
  have hprime : Nat.Prime 53 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_8 : blockSum 8 = 2 ^ 3 * 1531 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_8_0, nth_8_1, nth_8_2, nth_8_3, nth_8_4, nth_8_5, nth_8_6, nth_8_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_4 :
    Nat.count Nat.Prime 3 = 1 := by
  rw [count_prime_eq_pop (N := 3) (B := 3) (f := 0)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_4 :
      (List.range' 3 0).countP primeB2 = 0 ∧
      (List.range' 3 2).countP primeB2 = 1 ∧
      (List.range' 3 4).countP primeB2 = 2 ∧
      (List.range' 3 8).countP primeB2 = 3 ∧
      (List.range' 3 10).countP primeB2 = 4 ∧
      (List.range' 3 14).countP primeB2 = 5 ∧
      (List.range' 3 16).countP primeB2 = 6 ∧
      (List.range' 3 20).countP primeB2 = 7 := by decide +kernel

private theorem nth_1_0 : Nat.nth Nat.Prime (1 + 0) = 3 := by
  have hcount : Nat.count Nat.Prime 3 = 1 + 0 :=
    count_start_4
  have hprime : Nat.Prime 3 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_1 : Nat.nth Nat.Prime (1 + 1) = 5 := by
  have hcount : Nat.count Nat.Prime 5 = 1 + 1 := by
    have h := count_add_interval (5 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (5 - 3)).countP primeB2 = 1 := by
      exact interval_counts_4.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 5 =
        Nat.count Nat.Prime 3 + 1 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 5 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_2 : Nat.nth Nat.Prime (1 + 2) = 7 := by
  have hcount : Nat.count Nat.Prime 7 = 1 + 2 := by
    have h := count_add_interval (7 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (7 - 3)).countP primeB2 = 2 := by
      exact interval_counts_4.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 7 =
        Nat.count Nat.Prime 3 + 2 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 7 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_3 : Nat.nth Nat.Prime (1 + 3) = 11 := by
  have hcount : Nat.count Nat.Prime 11 = 1 + 3 := by
    have h := count_add_interval (11 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (11 - 3)).countP primeB2 = 3 := by
      exact interval_counts_4.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 11 =
        Nat.count Nat.Prime 3 + 3 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 11 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_4 : Nat.nth Nat.Prime (1 + 4) = 13 := by
  have hcount : Nat.count Nat.Prime 13 = 1 + 4 := by
    have h := count_add_interval (13 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (13 - 3)).countP primeB2 = 4 := by
      exact interval_counts_4.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 13 =
        Nat.count Nat.Prime 3 + 4 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 13 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_5 : Nat.nth Nat.Prime (1 + 5) = 17 := by
  have hcount : Nat.count Nat.Prime 17 = 1 + 5 := by
    have h := count_add_interval (17 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (17 - 3)).countP primeB2 = 5 := by
      exact interval_counts_4.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 17 =
        Nat.count Nat.Prime 3 + 5 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 17 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_6 : Nat.nth Nat.Prime (1 + 6) = 19 := by
  have hcount : Nat.count Nat.Prime 19 = 1 + 6 := by
    have h := count_add_interval (19 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (19 - 3)).countP primeB2 = 6 := by
      exact interval_counts_4.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 19 =
        Nat.count Nat.Prime 3 + 6 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 19 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1_7 : Nat.nth Nat.Prime (1 + 7) = 23 := by
  have hcount : Nat.count Nat.Prime 23 = 1 + 7 := by
    have h := count_add_interval (23 - 3) 3
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3 (23 - 3)).countP primeB2 = 7 := by
      exact interval_counts_4.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 23 =
        Nat.count Nat.Prime 3 + 7 := h
    rw [count_start_4] at h'
    exact h'
  have hprime : Nat.Prime 23 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_1 : blockSum 1 = 2 ^ 4 * 97 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_1_0, nth_1_1, nth_1_2, nth_1_3, nth_1_4, nth_1_5, nth_1_6, nth_1_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_5 :
    Nat.count Nat.Prime 163 = 37 := by
  rw [count_prime_eq_pop (N := 163) (B := 163) (f := 4)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_5 :
      (List.range' 163 0).countP primeB2 = 0 ∧
      (List.range' 163 4).countP primeB2 = 1 ∧
      (List.range' 163 10).countP primeB2 = 2 ∧
      (List.range' 163 16).countP primeB2 = 3 ∧
      (List.range' 163 18).countP primeB2 = 4 ∧
      (List.range' 163 28).countP primeB2 = 5 ∧
      (List.range' 163 30).countP primeB2 = 6 ∧
      (List.range' 163 34).countP primeB2 = 7 := by decide +kernel

private theorem nth_37_0 : Nat.nth Nat.Prime (37 + 0) = 163 := by
  have hcount : Nat.count Nat.Prime 163 = 37 + 0 :=
    count_start_5
  have hprime : Nat.Prime 163 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_1 : Nat.nth Nat.Prime (37 + 1) = 167 := by
  have hcount : Nat.count Nat.Prime 167 = 37 + 1 := by
    have h := count_add_interval (167 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (167 - 163)).countP primeB2 = 1 := by
      exact interval_counts_5.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 167 =
        Nat.count Nat.Prime 163 + 1 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 167 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_2 : Nat.nth Nat.Prime (37 + 2) = 173 := by
  have hcount : Nat.count Nat.Prime 173 = 37 + 2 := by
    have h := count_add_interval (173 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (173 - 163)).countP primeB2 = 2 := by
      exact interval_counts_5.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 173 =
        Nat.count Nat.Prime 163 + 2 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 173 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_3 : Nat.nth Nat.Prime (37 + 3) = 179 := by
  have hcount : Nat.count Nat.Prime 179 = 37 + 3 := by
    have h := count_add_interval (179 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (179 - 163)).countP primeB2 = 3 := by
      exact interval_counts_5.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 179 =
        Nat.count Nat.Prime 163 + 3 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 179 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_4 : Nat.nth Nat.Prime (37 + 4) = 181 := by
  have hcount : Nat.count Nat.Prime 181 = 37 + 4 := by
    have h := count_add_interval (181 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (181 - 163)).countP primeB2 = 4 := by
      exact interval_counts_5.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 181 =
        Nat.count Nat.Prime 163 + 4 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 181 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_5 : Nat.nth Nat.Prime (37 + 5) = 191 := by
  have hcount : Nat.count Nat.Prime 191 = 37 + 5 := by
    have h := count_add_interval (191 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (191 - 163)).countP primeB2 = 5 := by
      exact interval_counts_5.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 191 =
        Nat.count Nat.Prime 163 + 5 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 191 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_6 : Nat.nth Nat.Prime (37 + 6) = 193 := by
  have hcount : Nat.count Nat.Prime 193 = 37 + 6 := by
    have h := count_add_interval (193 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (193 - 163)).countP primeB2 = 6 := by
      exact interval_counts_5.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 193 =
        Nat.count Nat.Prime 163 + 6 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 193 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_37_7 : Nat.nth Nat.Prime (37 + 7) = 197 := by
  have hcount : Nat.count Nat.Prime 197 = 37 + 7 := by
    have h := count_add_interval (197 - 163) 163
      (fun m _ hm2 => by omega)
    have hj : (List.range' 163 (197 - 163)).countP primeB2 = 7 := by
      exact interval_counts_5.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 197 =
        Nat.count Nat.Prime 163 + 7 := h
    rw [count_start_5] at h'
    exact h'
  have hprime : Nat.Prime 197 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_37 : blockSum 37 = 2 ^ 5 * 8179 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_37_0, nth_37_1, nth_37_2, nth_37_3, nth_37_4, nth_37_5, nth_37_6, nth_37_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_6 :
    Nat.count Nat.Prime 263 = 55 := by
  rw [count_prime_eq_pop (N := 263) (B := 263) (f := 5)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_6 :
      (List.range' 263 0).countP primeB2 = 0 ∧
      (List.range' 263 6).countP primeB2 = 1 ∧
      (List.range' 263 8).countP primeB2 = 2 ∧
      (List.range' 263 14).countP primeB2 = 3 ∧
      (List.range' 263 18).countP primeB2 = 4 ∧
      (List.range' 263 20).countP primeB2 = 5 ∧
      (List.range' 263 30).countP primeB2 = 6 ∧
      (List.range' 263 44).countP primeB2 = 7 := by decide +kernel

private theorem nth_55_0 : Nat.nth Nat.Prime (55 + 0) = 263 := by
  have hcount : Nat.count Nat.Prime 263 = 55 + 0 :=
    count_start_6
  have hprime : Nat.Prime 263 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_1 : Nat.nth Nat.Prime (55 + 1) = 269 := by
  have hcount : Nat.count Nat.Prime 269 = 55 + 1 := by
    have h := count_add_interval (269 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (269 - 263)).countP primeB2 = 1 := by
      exact interval_counts_6.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 269 =
        Nat.count Nat.Prime 263 + 1 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 269 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_2 : Nat.nth Nat.Prime (55 + 2) = 271 := by
  have hcount : Nat.count Nat.Prime 271 = 55 + 2 := by
    have h := count_add_interval (271 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (271 - 263)).countP primeB2 = 2 := by
      exact interval_counts_6.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 271 =
        Nat.count Nat.Prime 263 + 2 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 271 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_3 : Nat.nth Nat.Prime (55 + 3) = 277 := by
  have hcount : Nat.count Nat.Prime 277 = 55 + 3 := by
    have h := count_add_interval (277 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (277 - 263)).countP primeB2 = 3 := by
      exact interval_counts_6.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 277 =
        Nat.count Nat.Prime 263 + 3 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 277 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_4 : Nat.nth Nat.Prime (55 + 4) = 281 := by
  have hcount : Nat.count Nat.Prime 281 = 55 + 4 := by
    have h := count_add_interval (281 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (281 - 263)).countP primeB2 = 4 := by
      exact interval_counts_6.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 281 =
        Nat.count Nat.Prime 263 + 4 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 281 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_5 : Nat.nth Nat.Prime (55 + 5) = 283 := by
  have hcount : Nat.count Nat.Prime 283 = 55 + 5 := by
    have h := count_add_interval (283 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (283 - 263)).countP primeB2 = 5 := by
      exact interval_counts_6.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 283 =
        Nat.count Nat.Prime 263 + 5 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 283 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_6 : Nat.nth Nat.Prime (55 + 6) = 293 := by
  have hcount : Nat.count Nat.Prime 293 = 55 + 6 := by
    have h := count_add_interval (293 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (293 - 263)).countP primeB2 = 6 := by
      exact interval_counts_6.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 293 =
        Nat.count Nat.Prime 263 + 6 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 293 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_55_7 : Nat.nth Nat.Prime (55 + 7) = 307 := by
  have hcount : Nat.count Nat.Prime 307 = 55 + 7 := by
    have h := count_add_interval (307 - 263) 263
      (fun m _ hm2 => by omega)
    have hj : (List.range' 263 (307 - 263)).countP primeB2 = 7 := by
      exact interval_counts_6.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 307 =
        Nat.count Nat.Prime 263 + 7 := h
    rw [count_start_6] at h'
    exact h'
  have hprime : Nat.Prime 307 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_55 : blockSum 55 = 2 ^ 6 * 9857 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_55_0, nth_55_1, nth_55_2, nth_55_3, nth_55_4, nth_55_5, nth_55_6, nth_55_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_7 :
    Nat.count Nat.Prime 293 = 61 := by
  rw [count_prime_eq_pop (N := 293) (B := 293) (f := 5)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_7 :
      (List.range' 293 0).countP primeB2 = 0 ∧
      (List.range' 293 14).countP primeB2 = 1 ∧
      (List.range' 293 18).countP primeB2 = 2 ∧
      (List.range' 293 20).countP primeB2 = 3 ∧
      (List.range' 293 24).countP primeB2 = 4 ∧
      (List.range' 293 38).countP primeB2 = 5 ∧
      (List.range' 293 44).countP primeB2 = 6 ∧
      (List.range' 293 54).countP primeB2 = 7 := by decide +kernel

private theorem nth_61_0 : Nat.nth Nat.Prime (61 + 0) = 293 := by
  have hcount : Nat.count Nat.Prime 293 = 61 + 0 :=
    count_start_7
  have hprime : Nat.Prime 293 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_1 : Nat.nth Nat.Prime (61 + 1) = 307 := by
  have hcount : Nat.count Nat.Prime 307 = 61 + 1 := by
    have h := count_add_interval (307 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (307 - 293)).countP primeB2 = 1 := by
      exact interval_counts_7.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 307 =
        Nat.count Nat.Prime 293 + 1 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 307 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_2 : Nat.nth Nat.Prime (61 + 2) = 311 := by
  have hcount : Nat.count Nat.Prime 311 = 61 + 2 := by
    have h := count_add_interval (311 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (311 - 293)).countP primeB2 = 2 := by
      exact interval_counts_7.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 311 =
        Nat.count Nat.Prime 293 + 2 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 311 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_3 : Nat.nth Nat.Prime (61 + 3) = 313 := by
  have hcount : Nat.count Nat.Prime 313 = 61 + 3 := by
    have h := count_add_interval (313 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (313 - 293)).countP primeB2 = 3 := by
      exact interval_counts_7.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 313 =
        Nat.count Nat.Prime 293 + 3 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 313 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_4 : Nat.nth Nat.Prime (61 + 4) = 317 := by
  have hcount : Nat.count Nat.Prime 317 = 61 + 4 := by
    have h := count_add_interval (317 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (317 - 293)).countP primeB2 = 4 := by
      exact interval_counts_7.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 317 =
        Nat.count Nat.Prime 293 + 4 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 317 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_5 : Nat.nth Nat.Prime (61 + 5) = 331 := by
  have hcount : Nat.count Nat.Prime 331 = 61 + 5 := by
    have h := count_add_interval (331 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (331 - 293)).countP primeB2 = 5 := by
      exact interval_counts_7.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 331 =
        Nat.count Nat.Prime 293 + 5 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 331 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_6 : Nat.nth Nat.Prime (61 + 6) = 337 := by
  have hcount : Nat.count Nat.Prime 337 = 61 + 6 := by
    have h := count_add_interval (337 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (337 - 293)).countP primeB2 = 6 := by
      exact interval_counts_7.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 337 =
        Nat.count Nat.Prime 293 + 6 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 337 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_61_7 : Nat.nth Nat.Prime (61 + 7) = 347 := by
  have hcount : Nat.count Nat.Prime 347 = 61 + 7 := by
    have h := count_add_interval (347 - 293) 293
      (fun m _ hm2 => by omega)
    have hj : (List.range' 293 (347 - 293)).countP primeB2 = 7 := by
      exact interval_counts_7.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 347 =
        Nat.count Nat.Prime 293 + 7 := h
    rw [count_start_7] at h'
    exact h'
  have hprime : Nat.Prime 347 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_61 : blockSum 61 = 2 ^ 7 * 6397 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_61_0, nth_61_1, nth_61_2, nth_61_3, nth_61_4, nth_61_5, nth_61_6, nth_61_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_8 :
    Nat.count Nat.Prime 43 = 13 := by
  rw [count_prime_eq_pop (N := 43) (B := 43) (f := 2)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_8 :
      (List.range' 43 0).countP primeB2 = 0 ∧
      (List.range' 43 4).countP primeB2 = 1 ∧
      (List.range' 43 10).countP primeB2 = 2 ∧
      (List.range' 43 16).countP primeB2 = 3 ∧
      (List.range' 43 18).countP primeB2 = 4 ∧
      (List.range' 43 24).countP primeB2 = 5 ∧
      (List.range' 43 28).countP primeB2 = 6 ∧
      (List.range' 43 30).countP primeB2 = 7 := by decide +kernel

private theorem nth_13_0 : Nat.nth Nat.Prime (13 + 0) = 43 := by
  have hcount : Nat.count Nat.Prime 43 = 13 + 0 :=
    count_start_8
  have hprime : Nat.Prime 43 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_1 : Nat.nth Nat.Prime (13 + 1) = 47 := by
  have hcount : Nat.count Nat.Prime 47 = 13 + 1 := by
    have h := count_add_interval (47 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (47 - 43)).countP primeB2 = 1 := by
      exact interval_counts_8.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 47 =
        Nat.count Nat.Prime 43 + 1 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 47 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_2 : Nat.nth Nat.Prime (13 + 2) = 53 := by
  have hcount : Nat.count Nat.Prime 53 = 13 + 2 := by
    have h := count_add_interval (53 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (53 - 43)).countP primeB2 = 2 := by
      exact interval_counts_8.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 53 =
        Nat.count Nat.Prime 43 + 2 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 53 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_3 : Nat.nth Nat.Prime (13 + 3) = 59 := by
  have hcount : Nat.count Nat.Prime 59 = 13 + 3 := by
    have h := count_add_interval (59 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (59 - 43)).countP primeB2 = 3 := by
      exact interval_counts_8.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 59 =
        Nat.count Nat.Prime 43 + 3 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 59 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_4 : Nat.nth Nat.Prime (13 + 4) = 61 := by
  have hcount : Nat.count Nat.Prime 61 = 13 + 4 := by
    have h := count_add_interval (61 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (61 - 43)).countP primeB2 = 4 := by
      exact interval_counts_8.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 61 =
        Nat.count Nat.Prime 43 + 4 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 61 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_5 : Nat.nth Nat.Prime (13 + 5) = 67 := by
  have hcount : Nat.count Nat.Prime 67 = 13 + 5 := by
    have h := count_add_interval (67 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (67 - 43)).countP primeB2 = 5 := by
      exact interval_counts_8.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 67 =
        Nat.count Nat.Prime 43 + 5 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 67 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_6 : Nat.nth Nat.Prime (13 + 6) = 71 := by
  have hcount : Nat.count Nat.Prime 71 = 13 + 6 := by
    have h := count_add_interval (71 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (71 - 43)).countP primeB2 = 6 := by
      exact interval_counts_8.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 71 =
        Nat.count Nat.Prime 43 + 6 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 71 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_13_7 : Nat.nth Nat.Prime (13 + 7) = 73 := by
  have hcount : Nat.count Nat.Prime 73 = 13 + 7 := by
    have h := count_add_interval (73 - 43) 43
      (fun m _ hm2 => by omega)
    have hj : (List.range' 43 (73 - 43)).countP primeB2 = 7 := by
      exact interval_counts_8.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 73 =
        Nat.count Nat.Prime 43 + 7 := h
    rw [count_start_8] at h'
    exact h'
  have hprime : Nat.Prime 73 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_13 : blockSum 13 = 2 ^ 8 * 113 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_13_0, nth_13_1, nth_13_2, nth_13_3, nth_13_4, nth_13_5, nth_13_6, nth_13_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_9 :
    Nat.count Nat.Prime 3079 = 439 := by
  rw [count_prime_eq_pop (N := 3079) (B := 3079) (f := 9)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_9 :
      (List.range' 3079 0).countP primeB2 = 0 ∧
      (List.range' 3079 4).countP primeB2 = 1 ∧
      (List.range' 3079 10).countP primeB2 = 2 ∧
      (List.range' 3079 30).countP primeB2 = 3 ∧
      (List.range' 3079 40).countP primeB2 = 4 ∧
      (List.range' 3079 42).countP primeB2 = 5 ∧
      (List.range' 3079 58).countP primeB2 = 6 ∧
      (List.range' 3079 84).countP primeB2 = 7 := by decide +kernel

private theorem nth_439_0 : Nat.nth Nat.Prime (439 + 0) = 3079 := by
  have hcount : Nat.count Nat.Prime 3079 = 439 + 0 :=
    count_start_9
  have hprime : Nat.Prime 3079 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_1 : Nat.nth Nat.Prime (439 + 1) = 3083 := by
  have hcount : Nat.count Nat.Prime 3083 = 439 + 1 := by
    have h := count_add_interval (3083 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3083 - 3079)).countP primeB2 = 1 := by
      exact interval_counts_9.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3083 =
        Nat.count Nat.Prime 3079 + 1 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3083 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_2 : Nat.nth Nat.Prime (439 + 2) = 3089 := by
  have hcount : Nat.count Nat.Prime 3089 = 439 + 2 := by
    have h := count_add_interval (3089 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3089 - 3079)).countP primeB2 = 2 := by
      exact interval_counts_9.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3089 =
        Nat.count Nat.Prime 3079 + 2 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3089 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_3 : Nat.nth Nat.Prime (439 + 3) = 3109 := by
  have hcount : Nat.count Nat.Prime 3109 = 439 + 3 := by
    have h := count_add_interval (3109 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3109 - 3079)).countP primeB2 = 3 := by
      exact interval_counts_9.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3109 =
        Nat.count Nat.Prime 3079 + 3 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3109 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_4 : Nat.nth Nat.Prime (439 + 4) = 3119 := by
  have hcount : Nat.count Nat.Prime 3119 = 439 + 4 := by
    have h := count_add_interval (3119 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3119 - 3079)).countP primeB2 = 4 := by
      exact interval_counts_9.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3119 =
        Nat.count Nat.Prime 3079 + 4 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3119 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_5 : Nat.nth Nat.Prime (439 + 5) = 3121 := by
  have hcount : Nat.count Nat.Prime 3121 = 439 + 5 := by
    have h := count_add_interval (3121 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3121 - 3079)).countP primeB2 = 5 := by
      exact interval_counts_9.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3121 =
        Nat.count Nat.Prime 3079 + 5 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3121 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_6 : Nat.nth Nat.Prime (439 + 6) = 3137 := by
  have hcount : Nat.count Nat.Prime 3137 = 439 + 6 := by
    have h := count_add_interval (3137 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3137 - 3079)).countP primeB2 = 6 := by
      exact interval_counts_9.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3137 =
        Nat.count Nat.Prime 3079 + 6 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3137 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_439_7 : Nat.nth Nat.Prime (439 + 7) = 3163 := by
  have hcount : Nat.count Nat.Prime 3163 = 439 + 7 := by
    have h := count_add_interval (3163 - 3079) 3079
      (fun m _ hm2 => by omega)
    have hj : (List.range' 3079 (3163 - 3079)).countP primeB2 = 7 := by
      exact interval_counts_9.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 3163 =
        Nat.count Nat.Prime 3079 + 7 := h
    rw [count_start_9] at h'
    exact h'
  have hprime : Nat.Prime 3163 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_439 : blockSum 439 = 2 ^ 9 * 151381 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_439_0, nth_439_1, nth_439_2, nth_439_3, nth_439_4, nth_439_5, nth_439_6, nth_439_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_10 :
    Nat.count Nat.Prime 31751 = 3414 := by
  rw [count_prime_eq_pop (N := 31751) (B := 31751) (f := 12)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_10 :
      (List.range' 31751 0).countP primeB2 = 0 ∧
      (List.range' 31751 18).countP primeB2 = 1 ∧
      (List.range' 31751 20).countP primeB2 = 2 ∧
      (List.range' 31751 42).countP primeB2 = 3 ∧
      (List.range' 31751 48).countP primeB2 = 4 ∧
      (List.range' 31751 66).countP primeB2 = 5 ∧
      (List.range' 31751 96).countP primeB2 = 6 ∧
      (List.range' 31751 98).countP primeB2 = 7 := by decide +kernel

private theorem nth_3414_0 : Nat.nth Nat.Prime (3414 + 0) = 31751 := by
  have hcount : Nat.count Nat.Prime 31751 = 3414 + 0 :=
    count_start_10
  have hprime : Nat.Prime 31751 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_1 : Nat.nth Nat.Prime (3414 + 1) = 31769 := by
  have hcount : Nat.count Nat.Prime 31769 = 3414 + 1 := by
    have h := count_add_interval (31769 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31769 - 31751)).countP primeB2 = 1 := by
      exact interval_counts_10.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31769 =
        Nat.count Nat.Prime 31751 + 1 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31769 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_2 : Nat.nth Nat.Prime (3414 + 2) = 31771 := by
  have hcount : Nat.count Nat.Prime 31771 = 3414 + 2 := by
    have h := count_add_interval (31771 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31771 - 31751)).countP primeB2 = 2 := by
      exact interval_counts_10.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31771 =
        Nat.count Nat.Prime 31751 + 2 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31771 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_3 : Nat.nth Nat.Prime (3414 + 3) = 31793 := by
  have hcount : Nat.count Nat.Prime 31793 = 3414 + 3 := by
    have h := count_add_interval (31793 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31793 - 31751)).countP primeB2 = 3 := by
      exact interval_counts_10.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31793 =
        Nat.count Nat.Prime 31751 + 3 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31793 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_4 : Nat.nth Nat.Prime (3414 + 4) = 31799 := by
  have hcount : Nat.count Nat.Prime 31799 = 3414 + 4 := by
    have h := count_add_interval (31799 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31799 - 31751)).countP primeB2 = 4 := by
      exact interval_counts_10.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31799 =
        Nat.count Nat.Prime 31751 + 4 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31799 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_5 : Nat.nth Nat.Prime (3414 + 5) = 31817 := by
  have hcount : Nat.count Nat.Prime 31817 = 3414 + 5 := by
    have h := count_add_interval (31817 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31817 - 31751)).countP primeB2 = 5 := by
      exact interval_counts_10.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31817 =
        Nat.count Nat.Prime 31751 + 5 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31817 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_6 : Nat.nth Nat.Prime (3414 + 6) = 31847 := by
  have hcount : Nat.count Nat.Prime 31847 = 3414 + 6 := by
    have h := count_add_interval (31847 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31847 - 31751)).countP primeB2 = 6 := by
      exact interval_counts_10.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31847 =
        Nat.count Nat.Prime 31751 + 6 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31847 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_3414_7 : Nat.nth Nat.Prime (3414 + 7) = 31849 := by
  have hcount : Nat.count Nat.Prime 31849 = 3414 + 7 := by
    have h := count_add_interval (31849 - 31751) 31751
      (fun m _ hm2 => by omega)
    have hj : (List.range' 31751 (31849 - 31751)).countP primeB2 = 7 := by
      exact interval_counts_10.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 31849 =
        Nat.count Nat.Prime 31751 + 7 := h
    rw [count_start_10] at h'
    exact h'
  have hprime : Nat.Prime 31849 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_3414 : blockSum 3414 = 2 ^ 10 * 7900073 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_3414_0, nth_3414_1, nth_3414_2, nth_3414_3, nth_3414_4, nth_3414_5, nth_3414_6, nth_3414_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_11 :
    Nat.count Nat.Prime 9029 = 1121 := by
  rw [count_prime_eq_pop (N := 9029) (B := 9029) (f := 10)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_11 :
      (List.range' 9029 0).countP primeB2 = 0 ∧
      (List.range' 9029 12).countP primeB2 = 1 ∧
      (List.range' 9029 14).countP primeB2 = 2 ∧
      (List.range' 9029 20).countP primeB2 = 3 ∧
      (List.range' 9029 30).countP primeB2 = 4 ∧
      (List.range' 9029 38).countP primeB2 = 5 ∧
      (List.range' 9029 62).countP primeB2 = 6 ∧
      (List.range' 9029 74).countP primeB2 = 7 := by decide +kernel

private theorem nth_1121_0 : Nat.nth Nat.Prime (1121 + 0) = 9029 := by
  have hcount : Nat.count Nat.Prime 9029 = 1121 + 0 :=
    count_start_11
  have hprime : Nat.Prime 9029 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_1 : Nat.nth Nat.Prime (1121 + 1) = 9041 := by
  have hcount : Nat.count Nat.Prime 9041 = 1121 + 1 := by
    have h := count_add_interval (9041 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9041 - 9029)).countP primeB2 = 1 := by
      exact interval_counts_11.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9041 =
        Nat.count Nat.Prime 9029 + 1 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9041 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_2 : Nat.nth Nat.Prime (1121 + 2) = 9043 := by
  have hcount : Nat.count Nat.Prime 9043 = 1121 + 2 := by
    have h := count_add_interval (9043 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9043 - 9029)).countP primeB2 = 2 := by
      exact interval_counts_11.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9043 =
        Nat.count Nat.Prime 9029 + 2 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9043 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_3 : Nat.nth Nat.Prime (1121 + 3) = 9049 := by
  have hcount : Nat.count Nat.Prime 9049 = 1121 + 3 := by
    have h := count_add_interval (9049 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9049 - 9029)).countP primeB2 = 3 := by
      exact interval_counts_11.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9049 =
        Nat.count Nat.Prime 9029 + 3 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9049 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_4 : Nat.nth Nat.Prime (1121 + 4) = 9059 := by
  have hcount : Nat.count Nat.Prime 9059 = 1121 + 4 := by
    have h := count_add_interval (9059 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9059 - 9029)).countP primeB2 = 4 := by
      exact interval_counts_11.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9059 =
        Nat.count Nat.Prime 9029 + 4 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9059 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_5 : Nat.nth Nat.Prime (1121 + 5) = 9067 := by
  have hcount : Nat.count Nat.Prime 9067 = 1121 + 5 := by
    have h := count_add_interval (9067 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9067 - 9029)).countP primeB2 = 5 := by
      exact interval_counts_11.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9067 =
        Nat.count Nat.Prime 9029 + 5 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9067 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_6 : Nat.nth Nat.Prime (1121 + 6) = 9091 := by
  have hcount : Nat.count Nat.Prime 9091 = 1121 + 6 := by
    have h := count_add_interval (9091 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9091 - 9029)).countP primeB2 = 6 := by
      exact interval_counts_11.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9091 =
        Nat.count Nat.Prime 9029 + 6 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9091 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_1121_7 : Nat.nth Nat.Prime (1121 + 7) = 9103 := by
  have hcount : Nat.count Nat.Prime 9103 = 1121 + 7 := by
    have h := count_add_interval (9103 - 9029) 9029
      (fun m _ hm2 => by omega)
    have hj : (List.range' 9029 (9103 - 9029)).countP primeB2 = 7 := by
      exact interval_counts_11.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 9103 =
        Nat.count Nat.Prime 9029 + 7 := h
    rw [count_start_11] at h'
    exact h'
  have hprime : Nat.Prime 9103 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_1121 : blockSum 1121 = 2 ^ 11 * 320659 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_1121_0, nth_1121_1, nth_1121_2, nth_1121_3, nth_1121_4, nth_1121_5, nth_1121_6, nth_1121_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_12 :
    Nat.count Nat.Prime 114649 = 10841 := by
  rw [count_prime_eq_pop (N := 114649) (B := 114649) (f := 14)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_12 :
      (List.range' 114649 0).countP primeB2 = 0 ∧
      (List.range' 114649 10).countP primeB2 = 1 ∧
      (List.range' 114649 12).countP primeB2 = 2 ∧
      (List.range' 114649 22).countP primeB2 = 3 ∧
      (List.range' 114649 30).countP primeB2 = 4 ∧
      (List.range' 114649 40).countP primeB2 = 5 ∧
      (List.range' 114649 42).countP primeB2 = 6 ∧
      (List.range' 114649 64).countP primeB2 = 7 := by decide +kernel

private theorem nth_10841_0 : Nat.nth Nat.Prime (10841 + 0) = 114649 := by
  have hcount : Nat.count Nat.Prime 114649 = 10841 + 0 :=
    count_start_12
  have hprime : Nat.Prime 114649 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_1 : Nat.nth Nat.Prime (10841 + 1) = 114659 := by
  have hcount : Nat.count Nat.Prime 114659 = 10841 + 1 := by
    have h := count_add_interval (114659 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114659 - 114649)).countP primeB2 = 1 := by
      exact interval_counts_12.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114659 =
        Nat.count Nat.Prime 114649 + 1 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114659 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_2 : Nat.nth Nat.Prime (10841 + 2) = 114661 := by
  have hcount : Nat.count Nat.Prime 114661 = 10841 + 2 := by
    have h := count_add_interval (114661 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114661 - 114649)).countP primeB2 = 2 := by
      exact interval_counts_12.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114661 =
        Nat.count Nat.Prime 114649 + 2 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114661 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_3 : Nat.nth Nat.Prime (10841 + 3) = 114671 := by
  have hcount : Nat.count Nat.Prime 114671 = 10841 + 3 := by
    have h := count_add_interval (114671 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114671 - 114649)).countP primeB2 = 3 := by
      exact interval_counts_12.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114671 =
        Nat.count Nat.Prime 114649 + 3 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114671 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_4 : Nat.nth Nat.Prime (10841 + 4) = 114679 := by
  have hcount : Nat.count Nat.Prime 114679 = 10841 + 4 := by
    have h := count_add_interval (114679 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114679 - 114649)).countP primeB2 = 4 := by
      exact interval_counts_12.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114679 =
        Nat.count Nat.Prime 114649 + 4 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114679 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_5 : Nat.nth Nat.Prime (10841 + 5) = 114689 := by
  have hcount : Nat.count Nat.Prime 114689 = 10841 + 5 := by
    have h := count_add_interval (114689 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114689 - 114649)).countP primeB2 = 5 := by
      exact interval_counts_12.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114689 =
        Nat.count Nat.Prime 114649 + 5 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114689 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_6 : Nat.nth Nat.Prime (10841 + 6) = 114691 := by
  have hcount : Nat.count Nat.Prime 114691 = 10841 + 6 := by
    have h := count_add_interval (114691 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114691 - 114649)).countP primeB2 = 6 := by
      exact interval_counts_12.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114691 =
        Nat.count Nat.Prime 114649 + 6 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114691 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_10841_7 : Nat.nth Nat.Prime (10841 + 7) = 114713 := by
  have hcount : Nat.count Nat.Prime 114713 = 10841 + 7 := by
    have h := count_add_interval (114713 - 114649) 114649
      (fun m _ hm2 => by omega)
    have hj : (List.range' 114649 (114713 - 114649)).countP primeB2 = 7 := by
      exact interval_counts_12.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 114713 =
        Nat.count Nat.Prime 114649 + 7 := h
    rw [count_start_12] at h'
    exact h'
  have hprime : Nat.Prime 114713 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_10841 : blockSum 10841 = 2 ^ 12 * 25684961 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_10841_0, nth_10841_1, nth_10841_2, nth_10841_3, nth_10841_4, nth_10841_5, nth_10841_6, nth_10841_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_13 :
    Nat.count Nat.Prime 78101 = 7669 := by
  rw [count_prime_eq_pop (N := 78101) (B := 78101) (f := 13)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_13 :
      (List.range' 78101 0).countP primeB2 = 0 ∧
      (List.range' 78101 20).countP primeB2 = 1 ∧
      (List.range' 78101 36).countP primeB2 = 2 ∧
      (List.range' 78101 38).countP primeB2 = 3 ∧
      (List.range' 78101 56).countP primeB2 = 4 ∧
      (List.range' 78101 62).countP primeB2 = 5 ∧
      (List.range' 78101 66).countP primeB2 = 6 ∧
      (List.range' 78101 72).countP primeB2 = 7 := by decide +kernel

private theorem nth_7669_0 : Nat.nth Nat.Prime (7669 + 0) = 78101 := by
  have hcount : Nat.count Nat.Prime 78101 = 7669 + 0 :=
    count_start_13
  have hprime : Nat.Prime 78101 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_1 : Nat.nth Nat.Prime (7669 + 1) = 78121 := by
  have hcount : Nat.count Nat.Prime 78121 = 7669 + 1 := by
    have h := count_add_interval (78121 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78121 - 78101)).countP primeB2 = 1 := by
      exact interval_counts_13.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78121 =
        Nat.count Nat.Prime 78101 + 1 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78121 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_2 : Nat.nth Nat.Prime (7669 + 2) = 78137 := by
  have hcount : Nat.count Nat.Prime 78137 = 7669 + 2 := by
    have h := count_add_interval (78137 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78137 - 78101)).countP primeB2 = 2 := by
      exact interval_counts_13.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78137 =
        Nat.count Nat.Prime 78101 + 2 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78137 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_3 : Nat.nth Nat.Prime (7669 + 3) = 78139 := by
  have hcount : Nat.count Nat.Prime 78139 = 7669 + 3 := by
    have h := count_add_interval (78139 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78139 - 78101)).countP primeB2 = 3 := by
      exact interval_counts_13.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78139 =
        Nat.count Nat.Prime 78101 + 3 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78139 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_4 : Nat.nth Nat.Prime (7669 + 4) = 78157 := by
  have hcount : Nat.count Nat.Prime 78157 = 7669 + 4 := by
    have h := count_add_interval (78157 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78157 - 78101)).countP primeB2 = 4 := by
      exact interval_counts_13.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78157 =
        Nat.count Nat.Prime 78101 + 4 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78157 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_5 : Nat.nth Nat.Prime (7669 + 5) = 78163 := by
  have hcount : Nat.count Nat.Prime 78163 = 7669 + 5 := by
    have h := count_add_interval (78163 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78163 - 78101)).countP primeB2 = 5 := by
      exact interval_counts_13.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78163 =
        Nat.count Nat.Prime 78101 + 5 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78163 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_6 : Nat.nth Nat.Prime (7669 + 6) = 78167 := by
  have hcount : Nat.count Nat.Prime 78167 = 7669 + 6 := by
    have h := count_add_interval (78167 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78167 - 78101)).countP primeB2 = 6 := by
      exact interval_counts_13.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78167 =
        Nat.count Nat.Prime 78101 + 6 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78167 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_7669_7 : Nat.nth Nat.Prime (7669 + 7) = 78173 := by
  have hcount : Nat.count Nat.Prime 78173 = 7669 + 7 := by
    have h := count_add_interval (78173 - 78101) 78101
      (fun m _ hm2 => by omega)
    have hj : (List.range' 78101 (78173 - 78101)).countP primeB2 = 7 := by
      exact interval_counts_13.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 78173 =
        Nat.count Nat.Prime 78101 + 7 := h
    rw [count_start_13] at h'
    exact h'
  have hprime : Nat.Prime 78173 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_7669 : blockSum 7669 = 2 ^ 13 * 5963479 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_7669_0, nth_7669_1, nth_7669_2, nth_7669_3, nth_7669_4, nth_7669_5, nth_7669_6, nth_7669_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_14 :
    Nat.count Nat.Prime 83591 = 8157 := by
  rw [count_prime_eq_pop (N := 83591) (B := 83591) (f := 13)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_14 :
      (List.range' 83591 0).countP primeB2 = 0 ∧
      (List.range' 83591 6).countP primeB2 = 1 ∧
      (List.range' 83591 18).countP primeB2 = 2 ∧
      (List.range' 83591 26).countP primeB2 = 3 ∧
      (List.range' 83591 30).countP primeB2 = 4 ∧
      (List.range' 83591 48).countP primeB2 = 5 ∧
      (List.range' 83591 50).countP primeB2 = 6 ∧
      (List.range' 83591 62).countP primeB2 = 7 := by decide +kernel

private theorem nth_8157_0 : Nat.nth Nat.Prime (8157 + 0) = 83591 := by
  have hcount : Nat.count Nat.Prime 83591 = 8157 + 0 :=
    count_start_14
  have hprime : Nat.Prime 83591 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_1 : Nat.nth Nat.Prime (8157 + 1) = 83597 := by
  have hcount : Nat.count Nat.Prime 83597 = 8157 + 1 := by
    have h := count_add_interval (83597 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83597 - 83591)).countP primeB2 = 1 := by
      exact interval_counts_14.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83597 =
        Nat.count Nat.Prime 83591 + 1 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83597 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_2 : Nat.nth Nat.Prime (8157 + 2) = 83609 := by
  have hcount : Nat.count Nat.Prime 83609 = 8157 + 2 := by
    have h := count_add_interval (83609 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83609 - 83591)).countP primeB2 = 2 := by
      exact interval_counts_14.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83609 =
        Nat.count Nat.Prime 83591 + 2 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83609 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_3 : Nat.nth Nat.Prime (8157 + 3) = 83617 := by
  have hcount : Nat.count Nat.Prime 83617 = 8157 + 3 := by
    have h := count_add_interval (83617 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83617 - 83591)).countP primeB2 = 3 := by
      exact interval_counts_14.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83617 =
        Nat.count Nat.Prime 83591 + 3 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83617 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_4 : Nat.nth Nat.Prime (8157 + 4) = 83621 := by
  have hcount : Nat.count Nat.Prime 83621 = 8157 + 4 := by
    have h := count_add_interval (83621 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83621 - 83591)).countP primeB2 = 4 := by
      exact interval_counts_14.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83621 =
        Nat.count Nat.Prime 83591 + 4 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83621 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_5 : Nat.nth Nat.Prime (8157 + 5) = 83639 := by
  have hcount : Nat.count Nat.Prime 83639 = 8157 + 5 := by
    have h := count_add_interval (83639 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83639 - 83591)).countP primeB2 = 5 := by
      exact interval_counts_14.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83639 =
        Nat.count Nat.Prime 83591 + 5 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83639 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_6 : Nat.nth Nat.Prime (8157 + 6) = 83641 := by
  have hcount : Nat.count Nat.Prime 83641 = 8157 + 6 := by
    have h := count_add_interval (83641 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83641 - 83591)).countP primeB2 = 6 := by
      exact interval_counts_14.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83641 =
        Nat.count Nat.Prime 83591 + 6 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83641 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_8157_7 : Nat.nth Nat.Prime (8157 + 7) = 83653 := by
  have hcount : Nat.count Nat.Prime 83653 = 8157 + 7 := by
    have h := count_add_interval (83653 - 83591) 83591
      (fun m _ hm2 => by omega)
    have hj : (List.range' 83591 (83653 - 83591)).countP primeB2 = 7 := by
      exact interval_counts_14.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 83653 =
        Nat.count Nat.Prime 83591 + 7 := h
    rw [count_start_14] at h'
    exact h'
  have hprime : Nat.Prime 83653 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_8157 : blockSum 8157 = 2 ^ 14 * 3414293 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_8157_0, nth_8157_1, nth_8157_2, nth_8157_3, nth_8157_4, nth_8157_5, nth_8157_6, nth_8157_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_15 :
    Nat.count Nat.Prime 720257 = 58049 := by
  rw [count_prime_eq_pop (N := 720257) (B := 720257) (f := 16)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_15 :
      (List.range' 720257 0).countP primeB2 = 0 ∧
      (List.range' 720257 24).countP primeB2 = 1 ∧
      (List.range' 720257 26).countP primeB2 = 2 ∧
      (List.range' 720257 32).countP primeB2 = 3 ∧
      (List.range' 720257 42).countP primeB2 = 4 ∧
      (List.range' 720257 44).countP primeB2 = 5 ∧
      (List.range' 720257 54).countP primeB2 = 6 ∧
      (List.range' 720257 62).countP primeB2 = 7 := by decide +kernel

private theorem nth_58049_0 : Nat.nth Nat.Prime (58049 + 0) = 720257 := by
  have hcount : Nat.count Nat.Prime 720257 = 58049 + 0 :=
    count_start_15
  have hprime : Nat.Prime 720257 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_1 : Nat.nth Nat.Prime (58049 + 1) = 720281 := by
  have hcount : Nat.count Nat.Prime 720281 = 58049 + 1 := by
    have h := count_add_interval (720281 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720281 - 720257)).countP primeB2 = 1 := by
      exact interval_counts_15.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720281 =
        Nat.count Nat.Prime 720257 + 1 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720281 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_2 : Nat.nth Nat.Prime (58049 + 2) = 720283 := by
  have hcount : Nat.count Nat.Prime 720283 = 58049 + 2 := by
    have h := count_add_interval (720283 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720283 - 720257)).countP primeB2 = 2 := by
      exact interval_counts_15.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720283 =
        Nat.count Nat.Prime 720257 + 2 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720283 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_3 : Nat.nth Nat.Prime (58049 + 3) = 720289 := by
  have hcount : Nat.count Nat.Prime 720289 = 58049 + 3 := by
    have h := count_add_interval (720289 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720289 - 720257)).countP primeB2 = 3 := by
      exact interval_counts_15.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720289 =
        Nat.count Nat.Prime 720257 + 3 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720289 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_4 : Nat.nth Nat.Prime (58049 + 4) = 720299 := by
  have hcount : Nat.count Nat.Prime 720299 = 58049 + 4 := by
    have h := count_add_interval (720299 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720299 - 720257)).countP primeB2 = 4 := by
      exact interval_counts_15.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720299 =
        Nat.count Nat.Prime 720257 + 4 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720299 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_5 : Nat.nth Nat.Prime (58049 + 5) = 720301 := by
  have hcount : Nat.count Nat.Prime 720301 = 58049 + 5 := by
    have h := count_add_interval (720301 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720301 - 720257)).countP primeB2 = 5 := by
      exact interval_counts_15.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720301 =
        Nat.count Nat.Prime 720257 + 5 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720301 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_6 : Nat.nth Nat.Prime (58049 + 6) = 720311 := by
  have hcount : Nat.count Nat.Prime 720311 = 58049 + 6 := by
    have h := count_add_interval (720311 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720311 - 720257)).countP primeB2 = 6 := by
      exact interval_counts_15.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720311 =
        Nat.count Nat.Prime 720257 + 6 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720311 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_58049_7 : Nat.nth Nat.Prime (58049 + 7) = 720319 := by
  have hcount : Nat.count Nat.Prime 720319 = 58049 + 7 := by
    have h := count_add_interval (720319 - 720257) 720257
      (fun m _ hm2 => by omega)
    have hj : (List.range' 720257 (720319 - 720257)).countP primeB2 = 7 := by
      exact interval_counts_15.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 720319 =
        Nat.count Nat.Prime 720257 + 7 := h
    rw [count_start_15] at h'
    exact h'
  have hprime : Nat.Prime 720319 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_58049 : blockSum 58049 = 2 ^ 15 * 126665353 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_58049_0, nth_58049_1, nth_58049_2, nth_58049_3, nth_58049_4, nth_58049_5, nth_58049_6, nth_58049_7]
  norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_start_16 :
    Nat.count Nat.Prime 273551 = 23925 := by
  rw [count_prime_eq_pop (N := 273551) (B := 273551) (f := 15)
    (by norm_num) (by norm_num) (le_refl _) (by norm_num)
    primesList_prime primesList_complete]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval_counts_16 :
      (List.range' 273551 0).countP primeB2 = 0 ∧
      (List.range' 273551 18).countP primeB2 = 1 ∧
      (List.range' 273551 50).countP primeB2 = 2 ∧
      (List.range' 273551 62).countP primeB2 = 3 ∧
      (List.range' 273551 66).countP primeB2 = 4 ∧
      (List.range' 273551 78).countP primeB2 = 5 ∧
      (List.range' 273551 90).countP primeB2 = 6 ∧
      (List.range' 273551 92).countP primeB2 = 7 := by decide +kernel

private theorem nth_23925_0 : Nat.nth Nat.Prime (23925 + 0) = 273551 := by
  have hcount : Nat.count Nat.Prime 273551 = 23925 + 0 :=
    count_start_16
  have hprime : Nat.Prime 273551 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_1 : Nat.nth Nat.Prime (23925 + 1) = 273569 := by
  have hcount : Nat.count Nat.Prime 273569 = 23925 + 1 := by
    have h := count_add_interval (273569 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273569 - 273551)).countP primeB2 = 1 := by
      exact interval_counts_16.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273569 =
        Nat.count Nat.Prime 273551 + 1 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273569 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_2 : Nat.nth Nat.Prime (23925 + 2) = 273601 := by
  have hcount : Nat.count Nat.Prime 273601 = 23925 + 2 := by
    have h := count_add_interval (273601 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273601 - 273551)).countP primeB2 = 2 := by
      exact interval_counts_16.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273601 =
        Nat.count Nat.Prime 273551 + 2 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273601 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_3 : Nat.nth Nat.Prime (23925 + 3) = 273613 := by
  have hcount : Nat.count Nat.Prime 273613 = 23925 + 3 := by
    have h := count_add_interval (273613 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273613 - 273551)).countP primeB2 = 3 := by
      exact interval_counts_16.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273613 =
        Nat.count Nat.Prime 273551 + 3 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273613 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_4 : Nat.nth Nat.Prime (23925 + 4) = 273617 := by
  have hcount : Nat.count Nat.Prime 273617 = 23925 + 4 := by
    have h := count_add_interval (273617 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273617 - 273551)).countP primeB2 = 4 := by
      exact interval_counts_16.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273617 =
        Nat.count Nat.Prime 273551 + 4 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273617 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_5 : Nat.nth Nat.Prime (23925 + 5) = 273629 := by
  have hcount : Nat.count Nat.Prime 273629 = 23925 + 5 := by
    have h := count_add_interval (273629 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273629 - 273551)).countP primeB2 = 5 := by
      exact interval_counts_16.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273629 =
        Nat.count Nat.Prime 273551 + 5 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273629 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_6 : Nat.nth Nat.Prime (23925 + 6) = 273641 := by
  have hcount : Nat.count Nat.Prime 273641 = 23925 + 6 := by
    have h := count_add_interval (273641 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273641 - 273551)).countP primeB2 = 6 := by
      exact interval_counts_16.2.2.2.2.2.2.1
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273641 =
        Nat.count Nat.Prime 273551 + 6 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273641 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem nth_23925_7 : Nat.nth Nat.Prime (23925 + 7) = 273643 := by
  have hcount : Nat.count Nat.Prime 273643 = 23925 + 7 := by
    have h := count_add_interval (273643 - 273551) 273551
      (fun m _ hm2 => by omega)
    have hj : (List.range' 273551 (273643 - 273551)).countP primeB2 = 7 := by
      exact interval_counts_16.2.2.2.2.2.2.2
    rw [hj] at h
    have h' : Nat.count Nat.Prime 273643 =
        Nat.count Nat.Prime 273551 + 7 := h
    rw [count_start_16] at h'
    exact h'
  have hprime : Nat.Prime 273643 := by norm_num
  rw [← hcount]
  exact Nat.nth_count hprime

private theorem blockSum_23925 : blockSum 23925 = 2 ^ 16 * 9138347 := by
  unfold blockSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [nth_23925_0, nth_23925_1, nth_23925_2, nth_23925_3, nth_23925_4, nth_23925_5, nth_23925_6, nth_23925_7]
  norm_num

theorem h1 : ∀ n : ℕ, 2 < n → n ≤ 16 →
    ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ n * p := by
  intro n hn1 hn2
  interval_cases n
  · exact ⟨8, 1531, by norm_num, blockSum_8⟩
  · exact ⟨1, 97, by norm_num, blockSum_1⟩
  · exact ⟨37, 8179, by norm_num, blockSum_37⟩
  · exact ⟨55, 9857, by norm_num, blockSum_55⟩
  · exact ⟨61, 6397, by norm_num, blockSum_61⟩
  · exact ⟨13, 113, by norm_num, blockSum_13⟩
  · exact ⟨439, 151381, by norm_num, blockSum_439⟩
  · exact ⟨3414, 7900073, by norm_num, blockSum_3414⟩
  · exact ⟨1121, 320659, by norm_num, blockSum_1121⟩
  · exact ⟨10841, 25684961, by norm_num, blockSum_10841⟩
  · exact ⟨7669, 5963479, by norm_num, blockSum_7669⟩
  · exact ⟨8157, 3414293, by norm_num, blockSum_8157⟩
  · exact ⟨58049, 126665353, by norm_num, blockSum_58049⟩
  · exact ⟨23925, 9138347, by norm_num, blockSum_23925⟩

end OeisA122707H1

theorem OMA.solution : OMA.R_oeis_a122707_R1.H1 :=
  OeisA122707H1.h1
