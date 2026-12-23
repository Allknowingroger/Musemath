# oeis-a228424.R1.H1 — FULL proof

Stated H1: if
`8p + 1 = 9^k * ((12u+1)^2 + 8(3v)^2)`,
then at least `k+1` distinct naturals `x`
satisfy `p = x(x+1)/2 + y^2` for some `y`.

Proved in full in `ℤ[√-2]`: with
`α = (12u+1) + 6v√-2` and `π = 1 + √-2`,
the elements `π^j π̄^(2k-j) α` for
`j = 0, …, k` have norm `8p+1`, odd real
part and even imaginary part, giving the
representations; distinctness follows from
exact `π`-adic valuation `j`, since
`α ≡ 1` modulo `π`.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
