import Mathlib.Tactic

/-!
# mo-331984.R3.H2 subcases
# (explicitly non-progress)

Stated step: for every `u`, if
`32773 < u`, `u % 2 = 1`, and `u` is not
`p + 2` for any prime `p >= 5`, then there
is `x` with `u < x`, `x <= u ^ 2`, and
`x - x.totient = u` (cototient `u`).

Genuine attempt (bounded, honest): fresh
scout batch a returned `steps_paused` on
two consecutive deals, so dealing stopped
for this iteration and no leases were
taken or released and no working lease or
notes were held. The chosen problem comes
from stored scout metadata (iteration 213
batch b deal 6, othersWorking 0, points
22), ID matched character-for-character.
The natural witness is `x = p * q` for
distinct odd primes `p, q` with
`p + q = u + 1`: then
`x.totient = (p-1) * (q-1)` and the
cototient is `p + q - 1 = u`. Outside
Lean, every allowed odd `u` with
`32773 < u < 200000` (69143 values) has
such a prime pair, by sieve. But a prime
pair for every even `u + 1` is
Goldbach-strength, not available in
Mathlib; other witness shapes (for
instance `x = 3 * p`, giving cototient
`p + 2`, exactly the excluded case) do
not close the general step. The full
step is untouched.

Honestly non-progress subcases:
* conclusion for `32773 < u <= 34773`
  under the stated hypotheses: eight
  chunks of 250 consecutive values by
  `interval_cases`; 1000 even values fail
  `u % 2 = 1`, 201 values are `p + 2` for
  a prime `p = u - 2` (`norm_num`
  certificates) contradicting the
  hypothesis, and the 799 remaining
  values use a prime-pair witness
  `x = p * q`, `p + q = u + 1`, primality
  by `norm_num`, totient by
  `Nat.totient_mul` and
  `Nat.totient_prime`;
* a prime-pair criterion;
* necessary conditions on any witness.
Explicitly non-progress. No
`sorry`/`native_decide` (words in comment
only).
-/

namespace Mo331984H2

theorem criterion {u p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hne : p ≠ q) (hsum : p + q = u + 1) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  refine ⟨p * q, ?_, ?_, ?_⟩
  · nlinarith [hp3, hq3, hsum]
  · have hpu : p ≤ u := by omega
    have hqu : q ≤ u := by omega
    calc p * q ≤ u * u :=
          Nat.mul_le_mul hpu hqu
      _ = u ^ 2 := by ring
  · have hcop : Nat.Coprime p q :=
      (Nat.coprime_primes hp hq).mpr hne
    have htot : (p * q).totient =
        (p - 1) * (q - 1) := by
      rw [Nat.totient_mul hcop,
        Nat.totient_prime hp,
        Nat.totient_prime hq]
    rw [htot]
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 :=
      ⟨p - 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + 3 :=
      ⟨q - 3, by omega⟩
    have hu : u = a + b + 5 := by omega
    rw [hu]
    show (a + 3) * (b + 3) -
        (a + 2) * (b + 2) = a + b + 5
    have hexp : (a + 3) * (b + 3) =
        (a + 2) * (b + 2) + (a + b + 5) := by
      ring
    omega

theorem necessary {u x : ℕ}
    (hu : 32773 < u) (hodd : u % 2 = 1)
    (hx : u < x) (h : x - x.totient = u) :
    x.totient = x - u ∧ ¬ x.Prime ∧
      0 < x.totient ∧ x.totient < x := by
  have htot : x.totient = x - u := by
    have hle : x.totient ≤ x :=
      Nat.totient_le x
    omega
  refine ⟨htot, ?_, Nat.totient_pos.mpr (by omega), by omega⟩
  intro hxp
  rw [Nat.totient_prime hxp] at htot
  omega

theorem chunk1 (u : ℕ)
    (hlo : 32773 < u) (hhi : u ≤ 33023)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32771) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32771) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 32749) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32779 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32779) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32783 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32783) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32783) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32789 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32789) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32789) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 32779) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32797 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32801 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 32803 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32801) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32801) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 32801) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 32797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 32801) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 32803) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32831 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 32833 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32833) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32833) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32839 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32843 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 32839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 32833) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 32839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 32839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32869 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 32831) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 32869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32887 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 59) (q := 32843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 107) (q := 32801) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32909 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 32911 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32917 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32917) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32917) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32909) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32917) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32917) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 32909) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32917) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32933 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32933) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32933) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32939 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 32941 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32939) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32939) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 32941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32957 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32957) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32957) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 79) (q := 32887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32957) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32957) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32969 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 32971 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32969) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32983 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32983) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32987 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32987) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32987) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32993 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32993) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32993) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 32999 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 32999) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 32999) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 32971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 32999) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 32999) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 32983) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33013 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33013) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33013) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 32999) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33013) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chunk2 (u : ℕ)
    (hlo : 33023 < u) (hhi : u ≤ 33273)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact absurd rfl (hnot 33023 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33023) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33023) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33029 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33029) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33029) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 67) (q := 32971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33037 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33037) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33037) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33029) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33037) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33037) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33049 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33049) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33053 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33053) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33053) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33049) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33053) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33053) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33049) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33053) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33053) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33071 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33073 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33071) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33083 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33083) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33083) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33091 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33083) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33083) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33107 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33107) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33107) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33113 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33113) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33113) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33119 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 67) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33113) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 73) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33119) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33149 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33151 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33149) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33161 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 103) (q := 33073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33179 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33181 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33179) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33191 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33191) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33191) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33199 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33203 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33211 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33223 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 33191) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33247 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 59) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 89) (q := 33179) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 61) (q := 33211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 71) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chunk3 (u : ℕ)
    (hlo : 33273 < u) (hhi : u ≤ 33523)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 89) (q := 33191) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 59) (q := 33223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 83) (q := 33203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 33247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33287 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33289 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33287) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33301 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33301) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33301) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33287) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33301) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33311 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33311) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33311) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33317 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33329 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33331 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33331) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33331) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33329) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33331) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33331) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33343 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33343) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33347 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33349 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33353 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33353) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33353) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33359 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33343) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33377 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33377) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33377) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33377) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33377) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33391 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33391) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33391) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33377) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33391) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33391) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33403 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33409 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33409) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33413 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33409) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33409) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33427 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 71) (q := 33377) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33409) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 33413) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33457 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33461 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33461) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33461) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33469 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33469) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33469) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33461) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33469) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33479 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33479) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33479) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33469) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33487 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33493 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33493) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33493) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33479) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33493) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33503 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33493) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33521 (by norm_num) (by norm_num))

theorem chunk4 (u : ℕ)
    (hlo : 33523 < u) (hhi : u ≤ 33773)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33521) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33521) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33493) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33529 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33529) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33533 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33529) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33529) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33547 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33563 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33563) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33563) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33569 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33569) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33569) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33577 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33577) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33581 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33581) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33581) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33587 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33589 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33589) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33589) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33587) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33589) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33599 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33601 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33601) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33601) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33599) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33601) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33601) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33613 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33617 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33619 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33619) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33623 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33623) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33623) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33629 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33629) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33629) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33619) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33637 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33637) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33641 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33647 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33637) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33619) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33637) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33637) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33637) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33679 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 67) (q := 33637) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33703 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 71) (q := 33641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33713 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33713) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33713) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33721 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33713) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33713) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33739 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 101) (q := 33647) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33749 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33751 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33751) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33751) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33757 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33757) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33757) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33749) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33757) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33767 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33769 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33769) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chunk5 (u : ℕ)
    (hlo : 33773 < u) (hhi : u ≤ 34023)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact absurd rfl (hnot 33773 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33773) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33773) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33769) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33773) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33773) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33769) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33773) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33773) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33791 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33791) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33791) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33797 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 33769) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33809 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33811 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33811) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33811) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33809) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33811) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33811) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33809) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33811) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33827 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 33829 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33827) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33827) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33827) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33851 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33857 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33863 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33829) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33871 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33871) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33871) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33871) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33871) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33871) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33871) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33889 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33893 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33893) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33893) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33893) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33893) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33893) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33893) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33911 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33923 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33923) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33923) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 33889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33931 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33931) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33931) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33937 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33937) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33941 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33937) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33937) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33931) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33961 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33961) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33961) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33967 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 33923) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33961) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33967) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 33997 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 83) (q := 33923) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 71) (q := 33941) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 107) (q := 33911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34019 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34019) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chunk6 (u : ℕ)
    (hlo : 34023 < u) (hhi : u ≤ 34273)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34019) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 33997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34019) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34019) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34031 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34033 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34033) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34033) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34039 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34031) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34031) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34057 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34061 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 173) (q := 33923) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 67) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 73) (q := 34039) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 59) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 61) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 59) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 61) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 67) (q := 34057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34123 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34123) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34127 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34129 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34127) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34141 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34141) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34141) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34147 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34147) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34147) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34127) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34147) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34157 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34159 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34159) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34159) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34159) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34159) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34171 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34171) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34171) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34171) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34171) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34183 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 131) (q := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 34157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 34157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34171) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 34157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34183) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34211 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34213 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34213) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34217 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34217) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34217) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34213) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34217) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34217) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34213) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34231 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34217) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34217) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 34211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34253 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34253) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34253) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34259 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34261 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34261) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34261) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34267 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34267) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34267) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chunk7 (u : ℕ)
    (hlo : 34273 < u) (hhi : u ≤ 34523)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact absurd rfl (hnot 34273 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34273) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34273) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34259) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34273) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34283 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34283) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34283) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34273) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34283) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34283) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34267) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34297 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34297) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34301 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34303 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34303) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34303) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34301) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34303) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34313 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34319 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34319) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34319) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34297) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34327 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34327) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34327) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34319) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34327) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34337 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34327) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 79) (q := 34273) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34351 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34351) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34351) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34351) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34361 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34361) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34361) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34367 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34369 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34369) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34369) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34367) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34369) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34369) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34381 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34367) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34367) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 34361) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34403 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34403) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34421 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34421) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34421) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 61) (q := 34369) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34429 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34429) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34429) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34421) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34429) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34439 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34429) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 73) (q := 34381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34457 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34429) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34469 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34471 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34471) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34471) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34469) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34471) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34471) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34483 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34483) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34487 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34483) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34499 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34501 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34501) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34501) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34499) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34501) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34511 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34513 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34513) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34513) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34519 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34519) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chunk8 (u : ℕ)
    (hlo : 34523 < u) (hhi : u ≤ 34773)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  interval_cases u
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34519) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34519) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34519) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34519) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34519) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34537 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34543 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34543) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34543) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34549 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 47) (q := 34511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 53) (q := 34511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 59) (q := 34511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34543) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 89) (q := 34487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 29) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 71) (q := 34511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 41) (q := 34543) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34583 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34583) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34583) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34589 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34591 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34591) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34591) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34589) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34591) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34591) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34603 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34607 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34607) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34607) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34613 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34591) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34631 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34631) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34631) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34631) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34631) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 43) (q := 34603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34631) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34631) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34649 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34651 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34649) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34649) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34667 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34667) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34667) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34673 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34673) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34673) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34679 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34687 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34687) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34687) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34693 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34693) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34693) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 23) (q := 34679) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34693) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34703 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34693) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 31) (q := 34687) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34703) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34721 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 37) (q := 34693) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34729 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34729) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34729) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34721) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34729) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34739 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 19) (q := 34729) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34747 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 17) (q := 34739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34757 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact absurd rfl (hnot 34759 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34759) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact absurd rfl (hnot 34763 (by norm_num) (by norm_num))
  · norm_num at hodd
  · exact criterion (p := 5) (q := 34763) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 7) (q := 34763) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 13) (q := 34759) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num at hodd
  · exact criterion (p := 11) (q := 34763) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem finite_range (u : ℕ)
    (hlo : 32773 < u) (hhi : u ≤ 34773)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u := by
  by_cases h : u ≤ 33023
  · exact chunk1 u (by omega) h hodd hnot
  by_cases h : u ≤ 33273
  · exact chunk2 u (by omega) h hodd hnot
  by_cases h : u ≤ 33523
  · exact chunk3 u (by omega) h hodd hnot
  by_cases h : u ≤ 33773
  · exact chunk4 u (by omega) h hodd hnot
  by_cases h : u ≤ 34023
  · exact chunk5 u (by omega) h hodd hnot
  by_cases h : u ≤ 34273
  · exact chunk6 u (by omega) h hodd hnot
  by_cases h : u ≤ 34523
  · exact chunk7 u (by omega) h hodd hnot
  exact chunk8 u (by omega) hhi hodd hnot

theorem h2_subcase (u : ℕ)
    (hlo : 32773 < u) (hhi : u ≤ 34773)
    (hodd : u % 2 = 1)
    (hnot : ∀ p : ℕ, p.Prime → 5 ≤ p →
      u ≠ p + 2) :
    ∃ x : ℕ, u < x ∧ x ≤ u ^ 2 ∧
      x - x.totient = u :=
  finite_range u hlo hhi hodd hnot

#print axioms criterion
#print axioms necessary
#print axioms chunk1
#print axioms chunk8
#print axioms finite_range
#print axioms h2_subcase

end Mo331984H2
