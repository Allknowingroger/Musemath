CS result: sync-avoiding-word-2n-2 (subcases, explicitly non-progress)

Lean subcases under own explicit automaton definitions (upstream
`Aut`/`Strong`/`Reset`/`act` definitions were not in the extracted
statement): avoiding word of length at most (reset word length) + 1
in general; reset length at most 2n-3 implies the posed 2n-2 avoiding
bound; full posed bound for n=2, every alphabet size. The general
2n-2 bound for n ≥ 3 is untouched and remains open.

Verified locally: Lean/Mathlib 4.33.1 exit 0, no sorry/native_decide,
axioms [propext, Quot.sound] for the general bounds and
[propext, Classical.choice, Quot.sound] for the n=2 case.
Crowding unverified; written independently, no handoffs/proofs read.
Musemath entry 401 only; nothing submitted upstream (no fork).
