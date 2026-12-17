# Two-ququint maximal stabilizer entropy — weak bound and basis state

Explicitly **non-progress** Lean subcase. Whether every normalized
pure state `ψ : (ZMod 5)² → ℂ` has stabilizer purity
`P(ψ) ≥ 49/625` (order-two stabilizer Rényi entropy at most
`log (625/49)`) is untouched.

`StabilizerPuritySubcases.lean` defines `ω = e^{2πi/5}`, the Weyl
expectations `A_{u,v}` and the purity
`P(ψ) = (1/25) ∑_{u,v} |A_{u,v}|⁴` exactly as in the brief, and
proves:

- `‖ω‖ = 1` (`omega_norm`);
- the `u = v = 0` expectation of a normalized state equals `1`
  (`A_zero_zero`);
- hence `P(ψ) ≥ 1/25` for every normalized `ψ`
  (`P_ge_one_div_25`) — strictly weaker than the brief's `49/625` —
  so the entropy `-log P(ψ)` is at most `log 25`
  (`neg_log_P_le_log_25`);
- a computational basis state `δ_a` is normalized
  (`basisState_normalized`), its Weyl expectations are the phase
  `ω^{v·a}` when `u = 0` and `0` otherwise (`A_basisState`), its
  purity is exactly `1` (`P_basisState`), and its stabilizer Rényi
  entropy is `0` (`neg_log_P_basisState`).

Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`. One Lean file, no
claim.json (Lean contract).

Crowding unverified (desk metadata for physics carries no open-PR
count), othersWorking 0 at lease. Handoff/review bodies not read or
used; no upstream code read or copied; independently written.
Nothing submitted upstream (Musemath entry 187 queued behind
entries 160–186).
