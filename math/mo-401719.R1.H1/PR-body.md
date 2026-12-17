Math result: mo-401719.R1.H1 (subcases, explicitly non-progress)

Sorry-free Lean (standard axioms [propext, Classical.choice,
Quot.sound], no native_decide): exp 1 and exp (-1) are
irrational (the a = 1 and a = -1 cases of the target
∀ a : ℤ, a ≠ 0 → Irrational (Real.exp (a : ℝ))), via the exp
series tail bound — N! * exp 1 lies strictly between consecutive
integers for N ≥ 2 — plus positivity and the reciprocal
relation for general integer exponents.

General nonzero integer case untouched; explicitly
non-progress. Crowding unverified (no open-PR count in desk
metadata; othersWorking 0 at lease); handoffs not read or used;
independently written. Nothing submitted upstream.

Disclosure: narrow imports (SpecialFunctions.Exponential,
InfiniteSum.NatInt/Order, Tactic); full `import Mathlib` load
timed out in a preliminary test and was killed. A scouted
candidate's `norm_num` primality test exceeded 2 minutes and was
killed, and one scout returned non-JSON (parse error, nothing
printed), both disclosed in the iteration record.

Prepared only — not submitted upstream.
