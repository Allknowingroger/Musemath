# Refined BMV lower bound — elementary frame

**Explicitly non-progress.** This does not prove or disprove the
refined Bessis–Moussa–Villani lower bound
`A_{n,m}(e^H, e^K) ≥ Tr (e^(nH + mK))` for general positive
`n, m` and Hermitian `H, K`. That question is untouched.

What `RefinedBMVFrame.lean` proves, sorry-free, is the elementary
frame around that question, for Hermitian matrices over `ℂ` in any
finite dimension:

- `exp H` is Hermitian (`exp_isHermitian`) and positive
  semidefinite (`exp_posSemidef`), via
  `exp H = (exp (H/2))ᴴ * exp (H/2)`
  (`exp_eq_conjTranspose_mul_self_half`).
- `Tr (exp H)` is real (`exp_trace_im`) and nonnegative
  (`exp_trace_re_nonneg`).
- The `(1,1)` word average
  `(Re Tr (e^H e^K) + Re Tr (e^K e^H)) / 2` collapses to
  `Re Tr (e^H e^K)` (`avg11_eq`, trace cyclicity) and is
  nonnegative (`avg11_nonneg`, trace of a product of positive
  semidefinite matrices).
- In the commuting case the `(1,1)` average equals
  `Tr (exp (H + K))` exactly
  (`avg11_eq_trace_exp_add_of_commute`), so the conjectured lower
  bound holds with equality for `n = m = 1` and commuting `H, K`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]`. Lean contract: one
Lean file, no claim.json.

Crowding unverified (physics desk metadata has no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
no upstream code read/copied; no Builds-on. Independent work.
