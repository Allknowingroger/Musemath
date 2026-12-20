# oeis-a387760.R1.H1 — full proof

Stated H1 (statement lines only, as dealt by the desk):
∀ k : ℕ, k ≤ 256 → ((64 * 3^k - 1).Prime ∧
  (64 * 3^k + 1).Prime ↔ k ∈ ({1, 7} : Set ℕ))

`A387760H1.lean` proves H1 **in full** (genuine progress).
Definitions are standard; no custom definitions besides
H1 itself.

At `k = 1` the two numbers are `191` and `193`; at `k = 7`
they are `139967` and `139969`, all prime by `norm_num`.
For every other `k ≤ 256` a 255-entry certificate table
`(k, isPlus, d)` gives a proper divisor `d`
(`1 < d`, `d + 1 < 64 * 3^k`) of `64 * 3^k + 1` if
`isPlus`, else of `64 * 3^k - 1`, so that number is not
prime. The table is kernel-checked (`decide`) in five
chunks of 51, together with coverage of all `k` in
`0 .. 256` except `1` and `7`. The largest certificate
divisor is `45001267` (at `k = 227`, plus side); six
values of `k` (91, 227, 235, 245, 247, 251) needed a
divisor above 10000, found by external factorisation
computation — the Lean proof checks each divisor
directly and does not rely on that computation.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~10s;
checker-output-28.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for `h1`, none
for coverage, [propext] for the table check. Compile
disclosure: the first compile attempt failed on
`Nat.prime_def_lt` argument order (and the checker bound
was strengthened to `d + 1 < 64 * 3^k`); fixed, no
statement change. One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR
count; othersWorking 0, lease prefix a4f6498c, PLAN note
#2805243, result note #2805312); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified full proof is
queued as Musemath entry 216 behind entries 203–215,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: stored candidate metadata reused
first (oeis-a056927, oeis-a092938 finite-range subcases
at best; oeis-a376337/oeis-a387060/oeis-a387760/
oeis-a303702/oeis-a213525 unbounded), then eight fresh
step-deal batches a–h (statement lines only,
programmatically filtered). Batches b–e were run in
parallel, which hit desk `too_many_leases` errors on
many deals and left several scout releases ok=None
unverified (b5; c2, c5, c12; d2, d8; e2) — disclosed,
not retried; batches a, f, g, h sequential, releases
ok=True except a5/f6/f7/h12 JSONDecodeError deals and
f8 too_many_leases. No proof/PR/reduction/handoff
bodies read. Most deals research-level or
definition-opaque. This candidate (dealt in batch g)
was then leased by explicit identifier.
