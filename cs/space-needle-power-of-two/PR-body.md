# space-needle-power-of-two — non-progress subcases (entry 590)

Explicitly non-progress Lean subcases under own explicit
definitions; whether the catalogue's one-line sequence ever hits
a power of two is untouched. The shadow step `x ↦ x + oddPart x`
studied here is not claimed to be that sequence.

Odd-part basics, odd part one iff a power of two, and the
invariant that the initial odd part divides every later odd part
under the shadow step, so a start with odd part above one never
hits a power of two. Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, axioms [propext, Quot.sound] for
`scale_window` and exactly [propext, Classical.choice,
Quot.sound] for the other twelve printed theorems.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only — non-duplicate, not crowded by exact search, no
proof on main by path metadata; no bodies read, nothing copied
or used. Musemath-only; nothing submitted upstream.
