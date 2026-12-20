# oeis-a103794.R2.H1 — FULL proof

Stated H1 (statement lines only, as dealt by the desk):
∀ (p q : ℕ), p.Prime → ∀ [Fact q.Prime],
  (Finset.univ.filter (fun x : ZMod q => (x + 1) ^ p = x ^ p)).card
    = if p ∣ q - 1 then p - 1 else 0

`A103794H1.lean` proves H1 **in full** (theorem `A103794.h1`,
exact statement above). Definitions are standard; no custom
definitions besides H1 itself.

Proof outline: `x = 0` is never a solution. For `x ≠ 0`, put
`t = (x + 1) / x`; the equation is equivalent to `t ^ p = 1`
with `t ≠ 1` automatic, and `x = (t - 1)⁻¹` inverts this.
If `p ∤ q - 1`, the order of `t` divides both the prime `p`
and `q - 1`, so `t = 1`, contradiction: no solutions.
If `p ∣ q - 1`, cyclicity of `(ZMod q)ˣ` gives an element
`g` of order `p`; its `p` powers are distinct roots of
`X ^ p - 1`, and a degree-`p` polynomial over a field has at
most `p` roots, so the roots are exactly the powers. The
solutions are `(g ^ i - 1)⁻¹` for `1 ≤ i < p`: `p - 1` of them.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~7s; checker-output-20.txt in the
loop workspace), no `sorry`/`admit`/`native_decide` (the words
appear only in a comment), `#print axioms h1` =
[propext, Classical.choice, Quot.sound]. One Lean file, no
claim.json. Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, lease prefix 1d49178f, PLAN
note #2799088); handoffs/reviews not read or used; independent
work. Nothing submitted upstream (no fork blocker) — this
verified full proof is queued as Musemath entry 208 behind
entries 203–207, whose GitHub approval cards expired; it must
not be claimed posted until its push is read back verified.

Scouting disclosure: stored iteration-18/19 candidate metadata
reused first (all unbounded Goldbach-like/representation
steps), then five fresh step-deal batches a–e (16 deals each,
statement lines only, programmatically filtered;
JSONDecodeError deals c9, c11, c12, c13, e6; all scout
releases ok=True; no proof/PR/reduction/handoff bodies read).
Bounded audits not taken: Erdos835 Johnson step (the
distinct-values sufficient condition is a Johnson-graph
colouring; J(8,4) is not 5-colourable by exhaustive DSATUR
search, so that route fails for the smallest case) and
oeis-a220951 (a first primality search was stopped incomplete
and nothing is claimed from it).
