import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality

/-!
# oeis-a234504.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `140 < n` (and `10 < n`), there
are positive `k m` and `e` with `k + m = n`,
`4 * Nat.totient k + Nat.totient m = 4 * e` and
`(2 ^ e - 5).Prime`.
Bounded genuine-solve attempt under the user's
2026-12-23 "Try harder to genuinely solve the
problem" steer (eight scout batches;
OeisA109905 covering construction,
oeis-a068869 factorial-square and
oeis-a338472 Giuga-type analysed, searched and
released with notes, no elementary full proof;
the rest definition-opaque or research-level)
found no elementary full proof. This file proves
honestly non-progress subcases:

* the conclusion for every `140 < n <= 340`, by a
  200-entry certificate table `(n, k, m, e, fac k, fac m)`
  (one chunk of 200), kernel-checked validity
  (totient equation via factorisation certificates) and
  coverage; primality of `2 ^ e - 5` for the
  distinct `e <= 66` occurring is by Pratt/Lucas
  certificate trees (leaves `<= 20000` by own
  trial division, soundness proved; internal
  nodes by own binary modular exponentiation and
  Mathlib `lucas_primality`);
* criterion: any such `k m e` with `2 ^ e - 5`
  prime gives the conclusion;
* necessary condition: any witness satisfies
  `4 ∣ Nat.totient m`.

`n > 340` outside the criterion and the full H2
are untouched. This is explicitly non-progress.
Definitions are standard (`Nat.totient`,
`Nat.Prime`). Trial-division/powmod machinery
adapted from my own earlier entry
oeis-a228431.R1.H2 (entry 316).
No `sorry`/`admit`/`native_decide` (words in
this comment only). Raised `maxRecDepth` and
`decide +kernel` disclosed below.
-/

namespace A234504Sub

def trialList (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => if n < r * r then true
      else !(n % r == 0) && trialList n rs

def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialList p (List.range' 2 140)

theorem trialList_true_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, (∀ r ∈ l, 2 ≤ r) → trialList p l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro hl
    have hr : 2 ≤ r := hl r List.mem_cons_self
    have htail : trialList p rs = true :=
      ih (fun s hs => hl s (List.mem_cons_of_mem r hs))
    rw [trialList]
    by_cases hlt : p < r * r
    · rw [if_pos hlt]
    · rw [if_neg hlt, htail, Bool.and_true]
      have hndvd : ¬ r ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd r hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      have hmod : ¬ (p % r == 0) := by
        simp only [beq_iff_eq]
        exact fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h)
      simp [hmod]

theorem trialList_spec {n r : ℕ} {l : List ℕ}
    (h : trialList n l = true) (hsorted : l.Pairwise (· ≤ ·))
    (hr : r ∈ l) :
    n < r * r ∨ ¬ r ∣ n := by
  induction l with
  | nil => simp at hr
  | cons a as ih =>
    rw [List.pairwise_cons] at hsorted
    rw [trialList] at h
    by_cases hlt : n < a * a
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact Or.inl hlt
      · have har : a ≤ r := hsorted.1 r hr'
        left
        nlinarith
    · rw [if_neg hlt, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hr'
      · right
        have hmod : ¬ (n % r == 0) := by simpa using h.1
        simp only [beq_iff_eq] at hmod
        exact fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · exact ih h.2 hsorted.2 hr'


set_option maxRecDepth 1000000 in
theorem prime_of_isPrimeBool {n : ℕ} (hn : n ≤ 20000)
    (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hrsq : n.minFac ^ 2 ≤ n :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hrle : n.minFac ≤ 141 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 140 :=
    List.mem_range'.mpr ⟨n.minFac - 2, by have := hrp.two_le; omega,
      by have := hrp.two_le; omega⟩
  have hsorted : (List.range' 2 140).Pairwise (· ≤ ·) := by decide
  rcases trialList_spec h.2 hsorted hmem with hlt | hndvd
  · nlinarith
  · exact hndvd hrdvd

/-- Binary modular exponentiation, tail recursive. -/
def powmodAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, result, _, 0 => result % p
  | base, result, k, fuel + 1 =>
      powmodAux p (base * base % p)
        (if k % 2 = 1 then result * base % p else result) (k / 2) fuel

def powmod (a p k : ℕ) : ℕ :=
  powmodAux p (a % p) 1 k (Nat.log2 k + 1)

theorem powmodAux_modEq (p : ℕ) : ∀ (fuel base result k : ℕ),
    k < 2 ^ fuel → powmodAux p base result k fuel ≡ result * base ^ k [MOD p] := by
  intro fuel
  induction fuel with
  | zero =>
      intro base result k hk
      simp only [powmodAux]
      interval_cases k <;> simp [Nat.ModEq]
  | succ fuel ih =>
      intro base result k hk
      simp only [powmodAux]
      have hk2 : k / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        calc k < 2 ^ (fuel + 1) := hk
          _ = 2 ^ fuel * 2 := by rw [pow_succ]
      have h := ih (base * base % p)
        (if k % 2 = 1 then result * base % p else result) (k / 2) hk2
      refine h.trans ?_
      by_cases hodd : k % 2 = 1
      · rw [if_pos hodd]
        have hk' : k = 2 * (k / 2) + 1 := by omega
        calc (result * base % p) * (base * base % p) ^ (k / 2)
            ≡ (result * base) * (base * base) ^ (k / 2) [MOD p] := by
              apply Nat.ModEq.mul
              · exact Nat.mod_modEq _ _
              · exact Nat.ModEq.pow _ (Nat.mod_modEq _ _)
          _ = result * base ^ k := by
              conv_rhs => rw [hk']
              rw [pow_succ, pow_mul, ← pow_two]
              ring
      · rw [if_neg hodd]
        have hk' : k = 2 * (k / 2) := by omega
        calc result * (base * base % p) ^ (k / 2)
            ≡ result * (base * base) ^ (k / 2) [MOD p] :=
              Nat.ModEq.mul_left _ (Nat.ModEq.pow _ (Nat.mod_modEq _ _))
          _ = result * base ^ k := by
              conv_rhs => rw [hk']
              rw [pow_mul, ← pow_two]

theorem powmod_modEq {a p k : ℕ} :
    powmod a p k ≡ a ^ k [MOD p] := by
  have hk : k < 2 ^ (Nat.log2 k + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (show (1:ℕ) < 2 by norm_num) k
  have h := powmodAux_modEq p (Nat.log2 k + 1) (a % p) 1 k hk
  refine h.trans ?_
  simp only [one_mul]
  exact Nat.ModEq.pow k (Nat.mod_modEq a p)

theorem powmod_lt {a p k : ℕ} (hp : 0 < p) : powmod a p k < p := by
  unfold powmod
  have : ∀ (fuel base result k : ℕ), powmodAux p base result k fuel < p := by
    intro fuel
    induction fuel with
    | zero => intro base result k; simp [powmodAux, Nat.mod_lt _ hp]
    | succ fuel ih => intro base result k; simp only [powmodAux]; exact ih _ _ _
  exact this _ _ _ _




/-- Pratt/Lucas primality certificate tree. -/
inductive Cert where
  | leaf (p : ℕ)
  | node (p a : ℕ) (fac : List (ℕ × ℕ × Cert))

def certPrime : Cert → ℕ
  | .leaf p => p
  | .node p _ _ => p

def certOk : ℕ → Cert → Bool
  | 0, _ => false
  | _ + 1, .leaf p => decide (p ≤ 20000) && isPrimeBool p
  | fuel + 1, .node p a fac =>
      decide (1 < p) &&
      decide ((fac.map (fun qe => qe.1 ^ qe.2.1)).prod = p - 1) &&
      decide (powmod a p (p - 1) = 1) &&
      fac.all (fun qe => decide (1 ≤ qe.2.1) &&
        decide (certPrime qe.2.2 = qe.1) &&
        certOk fuel qe.2.2 &&
        decide (powmod a p ((p - 1) / qe.1) ≠ 1))

theorem prime_of_certOk : ∀ (fuel : ℕ) (c : Cert),
    certOk fuel c = true → (certPrime c).Prime := by
  intro fuel
  induction fuel with
  | zero => intro c h; simp [certOk] at h
  | succ fuel ih =>
    intro c h
    cases c with
    | leaf p =>
      simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact prime_of_isPrimeBool h.1 h.2
    | node p a fac =>
      simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hp1, hprod⟩, hpow⟩, hfacb⟩ := h
      have hfac : ∀ qe ∈ fac, 1 ≤ qe.2.1 ∧ qe.1.Prime ∧
          powmod a p ((p - 1) / qe.1) ≠ 1 := by
        intro qe hqe
        have hh := List.all_eq_true.mp hfacb qe hqe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        obtain ⟨⟨⟨h1, hcp⟩, hok⟩, hne⟩ := hh
        exact ⟨h1, hcp ▸ ih qe.2.2 hok, hne⟩
      have hp0 : 0 < p := by omega
      show p.Prime
      apply lucas_primality p (a : ZMod p)
      · have h1 : ((powmod a p (p - 1) : ℕ) : ZMod p)
            = ((a ^ (p - 1) : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr powmod_modEq
        rw [hpow] at h1
        simp only [Nat.cast_one] at h1
        rw [← Nat.cast_pow]; exact h1.symm
      · intro q hq hqdvd hcontra
        rw [← hprod] at hqdvd
        obtain ⟨y, hy_mem, hy_dvd⟩ := (hq.prime.dvd_prod_iff).mp hqdvd
        obtain ⟨qe, hqe_mem, rfl⟩ := List.mem_map.mp hy_mem
        have hq_dvd_base : q ∣ qe.1 := hq.dvd_of_dvd_pow hy_dvd
        have hqe_prime : qe.1.Prime := (hfac qe hqe_mem).2.1
        have hq_eq : q = qe.1 := by
          rcases (Nat.prime_dvd_prime_iff_eq hq hqe_prime).mp hq_dvd_base with rfl | hh
          · have := hq.two_le; omega
        subst hq_eq
        have hcast : ((powmod a p ((p - 1) / qe.1) : ℕ) : ZMod p) = 1 := by
          have h1 : ((powmod a p ((p - 1) / qe.1) : ℕ) : ZMod p)
              = ((a ^ ((p - 1) / qe.1) : ℕ) : ZMod p) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr powmod_modEq
          rw [h1]; push_cast; exact hcontra
        have hmodeq : powmod a p ((p - 1) / qe.1) ≡ 1 [MOD p] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one]; exact hcast)
        have heq : powmod a p ((p - 1) / qe.1) = 1 :=
          Nat.ModEq.eq_of_lt_of_lt hmodeq (powmod_lt hp0) (by omega)
        exact (hfac qe hqe_mem).2.2 heq

/-- Totient from a prime factorisation list. -/
def phiFac (fac : List (ℕ × ℕ)) : ℕ :=
  (fac.map (fun pe => pe.1 ^ (pe.2 - 1) * (pe.1 - 1))).prod

theorem totient_of_fac {fac : List (ℕ × ℕ)}
    (hfac : ∀ pe ∈ fac, pe.1.Prime ∧ 1 ≤ pe.2)
    (hnd : (fac.map Prod.fst).Nodup) :
    Nat.totient ((fac.map (fun pe => pe.1 ^ pe.2)).prod) =
      phiFac fac := by
  induction fac with
  | nil => simp [phiFac]
  | cons pe rest ih =>
    obtain ⟨p, e⟩ := pe
    have hp : p.Prime := (hfac (p, e) (by simp)).1
    have he : 1 ≤ e := (hfac (p, e) (by simp)).2
    have hfac' : ∀ qe ∈ rest, qe.1.Prime ∧ 1 ≤ qe.2 :=
      fun qe hqe => hfac qe (List.mem_cons_of_mem _ hqe)
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp_not : p ∉ rest.map Prod.fst := by simpa using hnd.1
    have ih' := ih hfac' hnd.2
    have hcop_p : Nat.Coprime p
        ((rest.map (fun qe => qe.1 ^ qe.2)).prod) := by
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      obtain ⟨qe, hqe, rfl⟩ := List.mem_map.mp hq
      have hqe_prime : qe.1.Prime := (hfac' qe hqe).1
      have hne : p ≠ qe.1 := by
        intro hEq
        exact hp_not (hEq ▸ List.mem_map.mpr ⟨qe, hqe, rfl⟩)
      have hcop : Nat.Coprime p qe.1 := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        exact hne ((Nat.prime_dvd_prime_iff_eq hp hqe_prime).mp hdvd)
      exact hcop.pow_right qe.2
    have hcop : Nat.Coprime (p ^ e)
        ((rest.map (fun qe => qe.1 ^ qe.2)).prod) :=
      hcop_p.pow_left e
    simp only [List.map_cons, List.prod_cons, phiFac]
    rw [Nat.totient_mul hcop,
      Nat.totient_prime_pow hp (by omega : 0 < e)]
    rw [ih']
    rfl

theorem totient_eq_of_fac {x : ℕ} {fac : List (ℕ × ℕ)}
    (hprod : (fac.map (fun pe => pe.1 ^ pe.2)).prod = x)
    (hnd : (fac.map Prod.fst).Nodup)
    (hfacb : fac.all (fun pe => decide (1 ≤ pe.2) &&
      decide (pe.1 ≤ 20000) && isPrimeBool pe.1) = true) :
    Nat.totient x = phiFac fac := by
  have hfac : ∀ pe ∈ fac, pe.1.Prime ∧ 1 ≤ pe.2 := by
    intro pe hpe
    have hh := List.all_eq_true.mp hfacb pe hpe
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨prime_of_isPrimeBool hh.1.2 hh.2, hh.1.1⟩
  have h := totient_of_fac hfac hnd
  rwa [hprod] at h

/-- Primality of `2 ^ e - 5` for the distinct
exponents occurring in the table, by Pratt/Lucas
certificates. -/
theorem prime_of_e {e : ℕ}
    (he : e ∈ [3, 4, 6, 8, 10, 12, 18, 20, 26, 32, 36, 56, 66]) :
    (2 ^ e - 5).Prime := by
  fin_cases he
  · exact prime_of_certOk 10 (Cert.leaf 3) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.leaf 11) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.leaf 59) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.leaf 251) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.leaf 1019) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.leaf 4091) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 262139 2 [(2, 1, Cert.leaf 2), (53, 1, Cert.leaf 53), (2473, 1, Cert.leaf 2473)]) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 1048571 2 [(2, 1, Cert.leaf 2), (5, 1, Cert.leaf 5), (23, 1, Cert.leaf 23), (47, 1, Cert.leaf 47), (97, 1, Cert.leaf 97)]) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 67108859 2 [(2, 1, Cert.leaf 2), (479, 1, Cert.leaf 479), (70051, 1, Cert.node 70051 7 [(2, 1, Cert.leaf 2), (3, 1, Cert.leaf 3), (5, 2, Cert.leaf 5), (467, 1, Cert.leaf 467)])]) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 4294967291 2 [(2, 1, Cert.leaf 2), (5, 1, Cert.leaf 5), (19, 1, Cert.leaf 19), (22605091, 1, Cert.node 22605091 11 [(2, 1, Cert.leaf 2), (3, 1, Cert.leaf 3), (5, 1, Cert.leaf 5), (23, 1, Cert.leaf 23), (181, 2, Cert.leaf 181)])]) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 68719476731 2 [(2, 1, Cert.leaf 2), (5, 1, Cert.leaf 5), (6871947673, 1, Cert.node 6871947673 5 [(2, 3, Cert.leaf 2), (3, 1, Cert.leaf 3), (17, 1, Cert.leaf 17), (257, 1, Cert.leaf 257), (65537, 1, Cert.node 65537 3 [(2, 16, Cert.leaf 2)])])]) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 72057594037927931 6 [(2, 1, Cert.leaf 2), (5, 1, Cert.leaf 5), (1871, 1, Cert.leaf 1871), (2207, 1, Cert.leaf 2207), (2621, 1, Cert.leaf 2621), (665789, 1, Cert.node 665789 2 [(2, 2, Cert.leaf 2), (17, 1, Cert.leaf 17), (9791, 1, Cert.leaf 9791)])]) (by decide +kernel)
  · exact prime_of_certOk 10 (Cert.node 73786976294838206459 2 [(2, 1, Cert.leaf 2), (47, 1, Cert.leaf 47), (239831, 1, Cert.node 239831 7 [(2, 1, Cert.leaf 2), (5, 1, Cert.leaf 5), (29, 1, Cert.leaf 29), (827, 1, Cert.leaf 827)]), (3273004044197, 1, Cert.node 3273004044197 2 [(2, 2, Cert.leaf 2), (6949, 1, Cert.leaf 6949), (117750901, 1, Cert.node 117750901 2 [(2, 2, Cert.leaf 2), (3, 1, Cert.leaf 3), (5, 2, Cert.leaf 5), (392503, 1, Cert.node 392503 3 [(2, 1, Cert.leaf 2), (3, 1, Cert.leaf 3), (11, 1, Cert.leaf 11), (19, 1, Cert.leaf 19), (313, 1, Cert.leaf 313)])])])]) (by decide +kernel)

/-- Certificate entry: `(n, k, m, e)`. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

def entryOk (e : Entry) : Bool :=
  decide (0 < e.2.1) &&
  decide (0 < e.2.2.1) &&
  decide (e.2.1 + e.2.2.1 = e.1) &&
  decide ((e.2.2.2.2.1.map (fun pe => pe.1 ^ pe.2)).prod = e.2.1) &&
  decide (e.2.2.2.2.1.map Prod.fst).Nodup &&
  e.2.2.2.2.1.all (fun pe => decide (1 ≤ pe.2) &&
    decide (pe.1 ≤ 20000) && isPrimeBool pe.1) &&
  decide ((e.2.2.2.2.2.map (fun pe => pe.1 ^ pe.2)).prod = e.2.2.1) &&
  decide (e.2.2.2.2.2.map Prod.fst).Nodup &&
  e.2.2.2.2.2.all (fun pe => decide (1 ≤ pe.2) &&
    decide (pe.1 ≤ 20000) && isPrimeBool pe.1) &&
  decide (4 * phiFac e.2.2.2.2.1 +
    phiFac e.2.2.2.2.2 = 4 * e.2.2.2.1) &&
  decide (e.2.2.2.1 ∈
    [3, 4, 6, 8, 10, 12, 18, 20, 26, 32, 36, 56, 66])

def allEntries : List Entry → Bool
  | [] => true
  | e :: es => entryOk e && allEntries es

theorem entryOk_of_mem {e : Entry} {l : List Entry}
    (hl : allEntries l = true) (he : e ∈ l) :
    entryOk e = true := by
  induction l with
  | nil => simp at he
  | cons a as ih =>
    simp only [allEntries, Bool.and_eq_true] at hl
    rcases List.mem_cons.mp he with rfl | he'
    · exact hl.1
    · exact ih hl.2 he'

def table1 : List Entry := [(141, 5, 136, 20, [(5, 1)], [(2, 3), (17, 1)]), (142, 6, 136, 18, [(2, 1), (3, 1)], [(2, 3), (17, 1)]), (143, 11, 132, 20, [(11, 1)], [(2, 2), (3, 1), (11, 1)]), (144, 14, 130, 18, [(2, 1), (7, 1)], [(2, 1), (5, 1), (13, 1)]), (145, 15, 130, 20, [(3, 1), (5, 1)], [(2, 1), (5, 1), (13, 1)]), (146, 10, 136, 20, [(2, 1), (5, 1)], [(2, 3), (17, 1)]), (147, 7, 140, 18, [(7, 1)], [(2, 2), (5, 1), (7, 1)]), (148, 16, 132, 18, [(2, 4)], [(2, 2), (3, 1), (11, 1)]), (149, 9, 140, 18, [(3, 2)], [(2, 2), (5, 1), (7, 1)]), (150, 4, 146, 20, [(2, 2)], [(2, 1), (73, 1)]), (151, 7, 144, 18, [(7, 1)], [(2, 4), (3, 2)]), (152, 20, 132, 18, [(2, 2), (5, 1)], [(2, 2), (3, 1), (11, 1)]), (153, 3, 150, 12, [(3, 1)], [(2, 1), (3, 1), (5, 2)]), (154, 4, 150, 12, [(2, 2)], [(2, 1), (3, 1), (5, 2)]), (155, 3, 152, 20, [(3, 1)], [(2, 3), (19, 1)]), (156, 6, 150, 12, [(2, 1), (3, 1)], [(2, 1), (3, 1), (5, 2)]), (157, 4, 153, 26, [(2, 2)], [(3, 2), (17, 1)]), (158, 14, 144, 18, [(2, 1), (7, 1)], [(2, 4), (3, 2)]), (159, 15, 144, 20, [(3, 1), (5, 1)], [(2, 4), (3, 2)]), (160, 16, 144, 20, [(2, 4)], [(2, 4), (3, 2)]), (161, 11, 150, 20, [(11, 1)], [(2, 1), (3, 1), (5, 2)]), (162, 18, 144, 18, [(2, 1), (3, 2)], [(2, 4), (3, 2)]), (163, 3, 160, 18, [(3, 1)], [(2, 5), (5, 1)]), (164, 4, 160, 18, [(2, 2)], [(2, 5), (5, 1)]), (165, 9, 156, 18, [(3, 2)], [(2, 2), (3, 1), (13, 1)]), (166, 6, 160, 18, [(2, 1), (3, 1)], [(2, 5), (5, 1)]), (167, 15, 152, 26, [(3, 1), (5, 1)], [(2, 3), (19, 1)]), (168, 8, 160, 20, [(2, 3)], [(2, 5), (5, 1)]), (169, 16, 153, 32, [(2, 4)], [(3, 2), (17, 1)]), (170, 14, 156, 18, [(2, 1), (7, 1)], [(2, 2), (3, 1), (13, 1)]), (171, 15, 156, 20, [(3, 1), (5, 1)], [(2, 2), (3, 1), (13, 1)]), (172, 12, 160, 20, [(2, 2), (3, 1)], [(2, 5), (5, 1)]), (173, 3, 170, 18, [(3, 1)], [(2, 1), (5, 1), (17, 1)]), (174, 4, 170, 18, [(2, 2)], [(2, 1), (5, 1), (17, 1)]), (175, 7, 168, 18, [(7, 1)], [(2, 3), (3, 1), (7, 1)]), (176, 6, 170, 18, [(2, 1), (3, 1)], [(2, 1), (5, 1), (17, 1)]), (177, 9, 168, 18, [(3, 2)], [(2, 3), (3, 1), (7, 1)]), (178, 8, 170, 20, [(2, 3)], [(2, 1), (5, 1), (17, 1)]), (179, 5, 174, 18, [(5, 1)], [(2, 1), (3, 1), (29, 1)]), (180, 30, 150, 18, [(2, 1), (3, 1), (5, 1)], [(2, 1), (3, 1), (5, 2)]), (181, 7, 174, 20, [(7, 1)], [(2, 1), (3, 1), (29, 1)]), (182, 8, 174, 18, [(2, 3)], [(2, 1), (3, 1), (29, 1)]), (183, 9, 174, 20, [(3, 2)], [(2, 1), (3, 1), (29, 1)]), (184, 10, 174, 18, [(2, 1), (5, 1)], [(2, 1), (3, 1), (29, 1)]), (185, 3, 182, 20, [(3, 1)], [(2, 1), (7, 1), (13, 1)]), (186, 12, 174, 18, [(2, 2), (3, 1)], [(2, 1), (3, 1), (29, 1)]), (187, 7, 180, 18, [(7, 1)], [(2, 2), (3, 2), (5, 1)]), (188, 6, 182, 20, [(2, 1), (3, 1)], [(2, 1), (7, 1), (13, 1)]), (189, 9, 180, 18, [(3, 2)], [(2, 2), (3, 2), (5, 1)]), (190, 12, 178, 26, [(2, 2), (3, 1)], [(2, 1), (89, 1)]), (191, 26, 165, 32, [(2, 1), (13, 1)], [(3, 1), (5, 1), (11, 1)]), (192, 18, 174, 20, [(2, 1), (3, 2)], [(2, 1), (3, 1), (29, 1)]), (193, 3, 190, 20, [(3, 1)], [(2, 1), (5, 1), (19, 1)]), (194, 14, 180, 18, [(2, 1), (7, 1)], [(2, 2), (3, 2), (5, 1)]), (195, 3, 192, 18, [(3, 1)], [(2, 6), (3, 1)]), (196, 4, 192, 18, [(2, 2)], [(2, 6), (3, 1)]), (197, 5, 192, 20, [(5, 1)], [(2, 6), (3, 1)]), (198, 6, 192, 18, [(2, 1), (3, 1)], [(2, 6), (3, 1)]), (199, 4, 195, 26, [(2, 2)], [(3, 1), (5, 1), (13, 1)]), (200, 8, 192, 20, [(2, 3)], [(2, 6), (3, 1)]), (201, 6, 195, 26, [(2, 1), (3, 1)], [(3, 1), (5, 1), (13, 1)]), (202, 10, 192, 20, [(2, 1), (5, 1)], [(2, 6), (3, 1)]), (203, 1, 202, 26, [], [(2, 1), (101, 1)]), (204, 12, 192, 20, [(2, 2), (3, 1)], [(2, 6), (3, 1)]), (205, 15, 190, 26, [(3, 1), (5, 1)], [(2, 1), (5, 1), (19, 1)]), (206, 16, 190, 26, [(2, 4)], [(2, 1), (5, 1), (19, 1)]), (207, 3, 204, 18, [(3, 1)], [(2, 2), (3, 1), (17, 1)]), (208, 4, 204, 18, [(2, 2)], [(2, 2), (3, 1), (17, 1)]), (209, 5, 204, 20, [(5, 1)], [(2, 2), (3, 1), (17, 1)]), (210, 6, 204, 18, [(2, 1), (3, 1)], [(2, 2), (3, 1), (17, 1)]), (211, 3, 208, 26, [(3, 1)], [(2, 4), (13, 1)]), (212, 8, 204, 20, [(2, 3)], [(2, 2), (3, 1), (17, 1)]), (213, 13, 200, 32, [(13, 1)], [(2, 3), (5, 2)]), (214, 10, 204, 20, [(2, 1), (5, 1)], [(2, 2), (3, 1), (17, 1)]), (215, 11, 204, 26, [(11, 1)], [(2, 2), (3, 1), (17, 1)]), (216, 12, 204, 20, [(2, 2), (3, 1)], [(2, 2), (3, 1), (17, 1)]), (217, 7, 210, 18, [(7, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)]), (218, 18, 200, 26, [(2, 1), (3, 2)], [(2, 3), (5, 2)]), (219, 9, 210, 18, [(3, 2)], [(2, 1), (3, 1), (5, 1), (7, 1)]), (220, 4, 216, 20, [(2, 2)], [(2, 3), (3, 3)]), (221, 9, 212, 32, [(3, 2)], [(2, 2), (53, 1)]), (222, 6, 216, 20, [(2, 1), (3, 1)], [(2, 3), (3, 3)]), (223, 15, 208, 32, [(3, 1), (5, 1)], [(2, 4), (13, 1)]), (224, 14, 210, 18, [(2, 1), (7, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)]), (225, 3, 222, 20, [(3, 1)], [(2, 1), (3, 1), (37, 1)]), (226, 4, 222, 20, [(2, 2)], [(2, 1), (3, 1), (37, 1)]), (227, 3, 224, 26, [(3, 1)], [(2, 5), (7, 1)]), (228, 18, 210, 18, [(2, 1), (3, 2)], [(2, 1), (3, 1), (5, 1), (7, 1)]), (229, 9, 220, 26, [(3, 2)], [(2, 2), (5, 1), (11, 1)]), (230, 20, 210, 20, [(2, 2), (5, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)]), (231, 3, 228, 20, [(3, 1)], [(2, 2), (3, 1), (19, 1)]), (232, 4, 228, 20, [(2, 2)], [(2, 2), (3, 1), (19, 1)]), (233, 13, 220, 32, [(13, 1)], [(2, 2), (5, 1), (11, 1)]), (234, 6, 228, 20, [(2, 1), (3, 1)], [(2, 2), (3, 1), (19, 1)]), (235, 5, 230, 26, [(5, 1)], [(2, 1), (5, 1), (23, 1)]), (236, 20, 216, 26, [(2, 2), (5, 1)], [(2, 3), (3, 3)]), (237, 3, 234, 20, [(3, 1)], [(2, 1), (3, 2), (13, 1)]), (238, 4, 234, 20, [(2, 2)], [(2, 1), (3, 2), (13, 1)]), (239, 15, 224, 32, [(3, 1), (5, 1)], [(2, 5), (7, 1)]), (240, 6, 234, 20, [(2, 1), (3, 1)], [(2, 1), (3, 2), (13, 1)]), (241, 3, 238, 26, [(3, 1)], [(2, 1), (7, 1), (17, 1)]), (242, 4, 238, 26, [(2, 2)], [(2, 1), (7, 1), (17, 1)]), (243, 3, 240, 18, [(3, 1)], [(2, 4), (3, 1), (5, 1)]), (244, 4, 240, 18, [(2, 2)], [(2, 4), (3, 1), (5, 1)]), (245, 5, 240, 20, [(5, 1)], [(2, 4), (3, 1), (5, 1)]), (246, 6, 240, 18, [(2, 1), (3, 1)], [(2, 4), (3, 1), (5, 1)]), (247, 3, 244, 32, [(3, 1)], [(2, 2), (61, 1)]), (248, 8, 240, 20, [(2, 3)], [(2, 4), (3, 1), (5, 1)]), (249, 15, 234, 26, [(3, 1), (5, 1)], [(2, 1), (3, 2), (13, 1)]), (250, 10, 240, 20, [(2, 1), (5, 1)], [(2, 4), (3, 1), (5, 1)]), (251, 1, 250, 26, [], [(2, 1), (5, 3)]), (252, 12, 240, 20, [(2, 2), (3, 1)], [(2, 4), (3, 1), (5, 1)]), (253, 7, 246, 26, [(7, 1)], [(2, 1), (3, 1), (41, 1)]), (254, 20, 234, 26, [(2, 2), (5, 1)], [(2, 1), (3, 2), (13, 1)]), (255, 3, 252, 20, [(3, 1)], [(2, 2), (3, 2), (7, 1)]), (256, 4, 252, 20, [(2, 2)], [(2, 2), (3, 2), (7, 1)]), (257, 17, 240, 32, [(17, 1)], [(2, 4), (3, 1), (5, 1)]), (258, 6, 252, 20, [(2, 1), (3, 1)], [(2, 2), (3, 2), (7, 1)]), (259, 13, 246, 32, [(13, 1)], [(2, 1), (3, 1), (41, 1)]), (260, 14, 246, 26, [(2, 1), (7, 1)], [(2, 1), (3, 1), (41, 1)]), (261, 5, 256, 36, [(5, 1)], [(2, 8)]), (262, 22, 240, 26, [(2, 1), (11, 1)], [(2, 4), (3, 1), (5, 1)]), (263, 3, 260, 26, [(3, 1)], [(2, 2), (5, 1), (13, 1)]), (264, 4, 260, 26, [(2, 2)], [(2, 2), (5, 1), (13, 1)]), (265, 10, 255, 36, [(2, 1), (5, 1)], [(3, 1), (5, 1), (17, 1)]), (266, 6, 260, 26, [(2, 1), (3, 1)], [(2, 2), (5, 1), (13, 1)]), (267, 15, 252, 26, [(3, 1), (5, 1)], [(2, 2), (3, 2), (7, 1)]), (268, 16, 252, 26, [(2, 4)], [(2, 2), (3, 2), (7, 1)]), (269, 50, 219, 56, [(2, 1), (5, 2)], [(3, 1), (73, 1)]), (270, 54, 216, 36, [(2, 1), (3, 3)], [(2, 3), (3, 3)]), (271, 7, 264, 26, [(7, 1)], [(2, 3), (3, 1), (11, 1)]), (272, 20, 252, 26, [(2, 2), (5, 1)], [(2, 2), (3, 2), (7, 1)]), (273, 3, 270, 20, [(3, 1)], [(2, 1), (3, 3), (5, 1)]), (274, 4, 270, 20, [(2, 2)], [(2, 1), (3, 3), (5, 1)]), (275, 15, 260, 32, [(3, 1), (5, 1)], [(2, 2), (5, 1), (13, 1)]), (276, 6, 270, 20, [(2, 1), (3, 1)], [(2, 1), (3, 3), (5, 1)]), (277, 13, 264, 32, [(13, 1)], [(2, 3), (3, 1), (11, 1)]), (278, 14, 264, 26, [(2, 1), (7, 1)], [(2, 3), (3, 1), (11, 1)]), (279, 27, 252, 36, [(3, 3)], [(2, 2), (3, 2), (7, 1)]), (280, 20, 260, 32, [(2, 2), (5, 1)], [(2, 2), (5, 1), (13, 1)]), (281, 5, 276, 26, [(5, 1)], [(2, 2), (3, 1), (23, 1)]), (282, 18, 264, 26, [(2, 1), (3, 2)], [(2, 3), (3, 1), (11, 1)]), (283, 3, 280, 26, [(3, 1)], [(2, 3), (5, 1), (7, 1)]), (284, 4, 280, 26, [(2, 2)], [(2, 3), (5, 1), (7, 1)]), (285, 15, 270, 26, [(3, 1), (5, 1)], [(2, 1), (3, 3), (5, 1)]), (286, 6, 280, 26, [(2, 1), (3, 1)], [(2, 3), (5, 1), (7, 1)]), (287, 11, 276, 32, [(11, 1)], [(2, 2), (3, 1), (23, 1)]), (288, 12, 276, 26, [(2, 2), (3, 1)], [(2, 2), (3, 1), (23, 1)]), (289, 3, 286, 32, [(3, 1)], [(2, 1), (11, 1), (13, 1)]), (290, 20, 270, 26, [(2, 2), (5, 1)], [(2, 1), (3, 3), (5, 1)]), (291, 3, 288, 26, [(3, 1)], [(2, 5), (3, 2)]), (292, 4, 288, 26, [(2, 2)], [(2, 5), (3, 2)]), (293, 7, 286, 36, [(7, 1)], [(2, 1), (11, 1), (13, 1)]), (294, 6, 288, 26, [(2, 1), (3, 1)], [(2, 5), (3, 2)]), (295, 5, 290, 32, [(5, 1)], [(2, 1), (5, 1), (29, 1)]), (296, 16, 280, 32, [(2, 4)], [(2, 3), (5, 1), (7, 1)]), (297, 27, 270, 36, [(3, 3)], [(2, 1), (3, 3), (5, 1)]), (298, 8, 290, 32, [(2, 3)], [(2, 1), (5, 1), (29, 1)]), (299, 65, 234, 66, [(5, 1), (13, 1)], [(2, 1), (3, 2), (13, 1)]), (300, 30, 270, 26, [(2, 1), (3, 1), (5, 1)], [(2, 1), (3, 3), (5, 1)]), (301, 13, 288, 36, [(13, 1)], [(2, 5), (3, 2)]), (302, 12, 290, 32, [(2, 2), (3, 1)], [(2, 1), (5, 1), (29, 1)]), (303, 15, 288, 32, [(3, 1), (5, 1)], [(2, 5), (3, 2)]), (304, 16, 288, 32, [(2, 4)], [(2, 5), (3, 2)]), (305, 15, 290, 36, [(3, 1), (5, 1)], [(2, 1), (5, 1), (29, 1)]), (306, 42, 264, 32, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 1), (11, 1)]), (307, 7, 300, 26, [(7, 1)], [(2, 2), (3, 1), (5, 2)]), (308, 20, 288, 32, [(2, 2), (5, 1)], [(2, 5), (3, 2)]), (309, 3, 306, 26, [(3, 1)], [(2, 1), (3, 2), (17, 1)]), (310, 4, 306, 26, [(2, 2)], [(2, 1), (3, 2), (17, 1)]), (311, 3, 308, 32, [(3, 1)], [(2, 2), (7, 1), (11, 1)]), (312, 6, 306, 26, [(2, 1), (3, 1)], [(2, 1), (3, 2), (17, 1)]), (313, 3, 310, 32, [(3, 1)], [(2, 1), (5, 1), (31, 1)]), (314, 14, 300, 26, [(2, 1), (7, 1)], [(2, 2), (3, 1), (5, 2)]), (315, 3, 312, 26, [(3, 1)], [(2, 3), (3, 1), (13, 1)]), (316, 4, 312, 26, [(2, 2)], [(2, 3), (3, 1), (13, 1)]), (317, 7, 310, 36, [(7, 1)], [(2, 1), (5, 1), (31, 1)]), (318, 6, 312, 26, [(2, 1), (3, 1)], [(2, 3), (3, 1), (13, 1)]), (319, 9, 310, 36, [(3, 2)], [(2, 1), (5, 1), (31, 1)]), (320, 30, 290, 36, [(2, 1), (3, 1), (5, 1)], [(2, 1), (5, 1), (29, 1)]), (321, 15, 306, 32, [(3, 1), (5, 1)], [(2, 1), (3, 2), (17, 1)]), (322, 16, 306, 32, [(2, 4)], [(2, 1), (3, 2), (17, 1)]), (323, 50, 273, 56, [(2, 1), (5, 2)], [(3, 1), (7, 1), (13, 1)]), (324, 14, 310, 36, [(2, 1), (7, 1)], [(2, 1), (5, 1), (31, 1)]), (325, 7, 318, 32, [(7, 1)], [(2, 1), (3, 1), (53, 1)]), (326, 20, 306, 32, [(2, 2), (5, 1)], [(2, 1), (3, 2), (17, 1)]), (327, 9, 318, 32, [(3, 2)], [(2, 1), (3, 1), (53, 1)]), (328, 16, 312, 32, [(2, 4)], [(2, 3), (3, 1), (13, 1)]), (329, 11, 318, 36, [(11, 1)], [(2, 1), (3, 1), (53, 1)]), (330, 24, 306, 32, [(2, 3), (3, 1)], [(2, 1), (3, 2), (17, 1)]), (331, 4, 327, 56, [(2, 2)], [(3, 1), (109, 1)]), (332, 14, 318, 32, [(2, 1), (7, 1)], [(2, 1), (3, 1), (53, 1)]), (333, 21, 312, 36, [(3, 1), (7, 1)], [(2, 3), (3, 1), (13, 1)]), (334, 28, 306, 36, [(2, 2), (7, 1)], [(2, 1), (3, 2), (17, 1)]), (335, 50, 285, 56, [(2, 1), (5, 2)], [(3, 1), (5, 1), (19, 1)]), (336, 18, 318, 32, [(2, 1), (3, 2)], [(2, 1), (3, 1), (53, 1)]), (337, 7, 330, 26, [(7, 1)], [(2, 1), (3, 1), (5, 1), (11, 1)]), (338, 26, 312, 36, [(2, 1), (13, 1)], [(2, 3), (3, 1), (13, 1)]), (339, 3, 336, 26, [(3, 1)], [(2, 4), (3, 1), (7, 1)]), (340, 4, 336, 26, [(2, 2)], [(2, 4), (3, 1), (7, 1)])]

set_option maxRecDepth 1000000 in
theorem table1_check : allEntries table1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov :
    table1.map Prod.fst = List.range' 141 200 := by
  decide +kernel

theorem finite_range {n : ℕ} (hn : 140 < n)
    (hnle : n ≤ 340) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧
      (2 ^ e - 5).Prime := by
  have hmem : n ∈ List.range' 141 200 := by
    rw [List.mem_range']; exact ⟨n - 141, by omega, by omega⟩
  rw [← table1_cov] at hmem
  obtain ⟨en, hen_mem, hen_fst⟩ := List.mem_map.mp hmem
  have hok := entryOk_of_mem table1_check hen_mem
  simp only [entryOk, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  have hk := hok.1.1.1.1.1.1.1.1.1.1
  have hm := hok.1.1.1.1.1.1.1.1.1.2
  have hsum := hok.1.1.1.1.1.1.1.1.2
  have hkprod := hok.1.1.1.1.1.1.1.2
  have hknd := hok.1.1.1.1.1.1.2
  have hkfac := hok.1.1.1.1.1.2
  have hmprod := hok.1.1.1.1.2
  have hmnd := hok.1.1.1.2
  have hmfac := hok.1.1.2
  have hphi := hok.1.2
  have he := hok.2
  have htot : 4 * Nat.totient en.2.1 +
      Nat.totient en.2.2.1 = 4 * en.2.2.2.1 := by
    rw [totient_eq_of_fac hkprod hknd hkfac,
      totient_eq_of_fac hmprod hmnd hmfac]
    exact hphi
  exact ⟨en.2.1, en.2.2.1, en.2.2.2.1, hk, hm,
    by rw [hsum, hen_fst], htot, prime_of_e he⟩

theorem criterion {n k m e : ℕ} (hk : 0 < k)
    (hm : 0 < m) (hsum : k + m = n)
    (htot : 4 * Nat.totient k + Nat.totient m = 4 * e)
    (hp : (2 ^ e - 5).Prime) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧
      (2 ^ e - 5).Prime :=
  ⟨k, m, e, hk, hm, hsum, htot, hp⟩

theorem necessary_of_witness {k m e : ℕ}
    (htot : 4 * Nat.totient k + Nat.totient m = 4 * e) :
    4 ∣ Nat.totient m := by
  have : Nat.totient m = 4 * (e - Nat.totient k) := by omega
  rw [this]; exact Dvd.intro _ rfl

theorem h2_subcase :
    ∀ n : ℕ, 10 < n → 140 < n → n ≤ 340 →
      ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
        4 * Nat.totient k + Nat.totient m = 4 * e ∧
        (2 ^ e - 5).Prime := by
  intro n _ hn hnle
  exact finite_range hn hnle

#print axioms finite_range
#print axioms criterion
#print axioms necessary_of_witness
#print axioms h2_subcase
#print axioms prime_of_e
#print axioms table1_check
#print axioms table1_cov

end A234504Sub
