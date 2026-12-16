# Maximum dimension of a seven-qubit distance-two code — local Bloch bound

**Explicitly non-progress.** This does not determine, or improve the
known bounds on, the maximum rank (24, 25 or 26). It proves only the
standard one-qubit local constraint that any such code must satisfy.

Fix one qubit and write `X, Y, Z` for its Pauli operators. Abstractly
they are pairwise anticommuting Hermitian involutions on a complex
inner-product space. Let `P ≠ 0` be an orthogonal projector
(`star P = P`, `P * P = P`) detecting them in the Knill–Laflamme
sense:

```text
P * X * P = cX • P,   P * Y * P = cY • P,   P * Z * P = cZ • P.
```

`SevenQubitBlochBound.lean` proves, sorry-free:

- a nonzero idempotent has a unit vector `v` with `P v = v`;
- each detection scalar is the expectation `⟪v, A v⟫` in such a
  vector, hence is real (`cX.im = cY.im = cZ.im = 0`);
- the Bloch-ball bound
  `cX.re ^ 2 + cY.re ^ 2 + cZ.re ^ 2 ≤ 1`, by applying
  Cauchy–Schwarz to `B = cX.re • X + cY.re • Y + cZ.re • Z`, which
  satisfies `B * B = (cX.re ^ 2 + cY.re ^ 2 + cZ.re ^ 2) • 1` from
  the anticommutation relations;
- consequently each `|c.re| ≤ 1`.

In the seven-qubit problem this applies at every qubit `j` to
`X_j, Y_j, Z_j`: the local Bloch vector
`(c_{j,X}, c_{j,Y}, c_{j,Z})` of the code lies in the unit ball.
No rank bound is claimed.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]`. Lean contract: one
Lean file, no claim.json.

Crowding unverified (physics desk metadata has no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
no upstream code read/copied; no Builds-on. Independent work.
