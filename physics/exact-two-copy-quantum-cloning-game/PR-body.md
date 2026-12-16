# Physics result: exact-two-copy-quantum-cloning-game

**Explicitly non-progress.** Single-pair frame only; the exact
supremum of the four-challenge average pass probability over all
finite dimensions, states and response unitaries is untouched. No
supremum value is proved.

The Lean file proves, in coordinates `00, 01, 10, 11`: the Bell
projector `|Φ⁺⟩⟨Φ⁺|` is positive semidefinite, Hermitian,
idempotent and of trace one; its expectation in any positive
semidefinite trace-one density matrix lies in `[0, 1]`; hence an
average of four such pass probabilities lies in `[0, 1]`.

- File: `BellProjector.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Disclosure: physics catalogue titles/metadata were browsed while
scouting; no candidate from that browsing was leased - the leased
problem was the known remaining candidate from earlier iterations.

Prepared only — not submitted upstream.
