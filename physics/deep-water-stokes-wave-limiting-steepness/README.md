# Steepness of the extreme Stokes wave on deep water

Claimed interval: **s_ext ∈ [0, 29/100]**, explicitly
**non-progress**: the brief asks for a rigorous enclosure of width
at most 10^-8 around 0.14106348398…, and this interval has width
0.29. The numerical value is not used.

## Derivation

Write the extreme-wave free surface as a graph y = η(x) of period
λ (the wavelength), symmetric about the vertical lines through
crest and trough, with one crest and one trough per period and η
monotone between them — the standard structure of the Stokes-wave
family in the brief. Put the crest at x = 0; the adjacent trough
is then at x = λ/2, and the crest-to-trough height is
H = η(0) − η(λ/2).

Let θ be the inclination angle of the surface to the horizontal,
so η′(x) = tan θ wherever η is differentiable (everywhere except
the crest corner). Plotnikov & Toland proved that for the extreme
wave |θ| decreases monotonically from crest to trough, with
sup |θ| = 30° (the crest corner has included angle 120°). Hence

  |η′(x)| ≤ tan 30° = 1/√3   almost everywhere on (0, λ/2).

The profile is convex outside the crest, in particular Lipschitz,
so integrating from crest to trough,

  H = ∫₀^{λ/2} |η′(x)| dx ≤ λ/(2√3),
  s_ext = H/λ ≤ 1/(2√3) ≈ 0.28868 < 29/100.

The last inequality is exact rational arithmetic:
(1/(2√3))² = 1/12 < (29/100)² = 841/10000, since
10000 < 841·12 = 10092; `run.py` checks this with exact fractions.
The lower end 0 is trivial: H ≥ 0 and λ > 0.

## What is cited, what is proved here

The brief states both ends must be proved and offers no elementary
bound. The lower end is proved above. The upper end rests on the
published, proved Plotnikov–Toland angle-monotonicity/convexity
theorem for extreme Stokes waves, which is **cited, not reproved**
here; the integration from the angle bound to the steepness bound
and the exact rational rounding are the contribution of this
evidence. If a fully self-contained proof is required, this
enclosure should be read as conditional on that cited theorem.

References:

- P. I. Plotnikov & J. F. Toland, "Convexity of Stokes waves of
  extreme form", Arch. Rational Mech. Anal. 171 (2004), 349–416.
- "Almost extreme waves", J. Fluid Mech.,
  https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/almost-extreme-waves/619F16F4FD2F5E6C735FD940A0D02689
  (summary of the Plotnikov–Toland result: for the extreme wave
  |θ(u)| decreases monotonically on u ∈ [0, π] with
  sup |θ(u)| = 30°).

## Caveats

- Non-progress by a wide margin: width 0.29 versus the 10^-8
  target; no digit of s_ext is certified.
- Crowding unverified: desk metadata for physics carries no
  open-PR count. Handoff/review bodies were not read or used; no
  upstream code was read or copied.
