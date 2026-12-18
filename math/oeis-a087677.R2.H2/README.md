# oeis-a087677.R2.H2 — residue-class SUBCASE (non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ n : ℕ, 7 ≤ n → n % 3 = 2 → ∀ C : ℝ,
  1 ≤ ((n : ℝ) - 3) * (1 - C) → ((n : ℝ) - 3) * (1 - C) ≤ 2 →
  ∃ k : ℕ, ∀ j : ℕ,
    ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
    2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)

This is **not a proof of H2** and is explicitly non-progress
towards it. `A087677Subcase.lean` proves only the subcase
n % 27 ∈ {2, 11, 14, 20, 26} — five of the nine residue classes
with n % 3 = 2 — with some k ≤ 3 good. The remaining residues
5, 8, 17, 23 (mod 27) and the full H2 are untouched. A bounded
audit of the full statement found bad-step dynamics
θ_{k+1} = (nθ_k − (n−3)D_k)/3 with D_k ∈ {1,2} forcing the
witness j_k to avoid divisibility by 3, but no finite bound
valid for all n and C (survival time grows like log_3 n; on the
θ = 2 branch, bad step k needs 3^k ∣ n − 5).

Method: call k "bad" if some natural j has
1 ≤ (n−3)(j − C(n/3)^k) ≤ 2. Between consecutive bad steps with
witnesses j, j′, the integer D = nj − 3j′ satisfies
(n−3)D = nθ_k − 3θ_{k+1}, hence D ∈ {1,2} (transition lemma).
Step 0 is bad with j = 1, so D_0 = n − 3j_1 ≡ 2 (mod 3), giving
D_0 = 2 and n = 3j_1 + 2. If n % 9 = 2 then 3 ∣ j_1, so
D_1 = nj_1 − 3j_2 is divisible by 3, contradicting D_1 ∈ {1,2}.
If n % 27 = 14 (resp. 26), writing n = 27m+14 (resp. 27m+26)
gives j_1 = 9m+4 (resp. 9m+8), the transition equation forces
j_2 = 81m²+78m+18 (resp. 81m²+150m+69), so 3 ∣ j_2 and D_2 is
divisible by 3, again a contradiction. Definitions are standard
real arithmetic; no custom definitions besides H2 itself, so no
definition ambiguity. No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0 (see checker-output-15.txt in the loop
workspace), axioms [propext, Classical.choice, Quot.sound] for
both `subcase_residues` and `H2_subcase`.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
independently written, no upstream code read/copied; no Builds-on.
Nothing submitted upstream (no fork exists); Musemath entry 203.
Disclosure: this problem was first mis-leased under the identifier
oeis-a087677.R1.H2 (a different residue statement); a correction
note was posted to that lease and it was released before leasing
R2.H2. No work was done on R1.H2.
