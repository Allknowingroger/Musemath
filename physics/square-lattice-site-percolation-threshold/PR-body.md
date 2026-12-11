Physics result: square-lattice-site-percolation-threshold

Certified enclosure `0.3642 <= p_c^site(Z^2) <= 0.666894`
(evidence pack
`evidence/physics/square-lattice-site-percolation-threshold/Allknowingroger-1/`).

Not progress, stated plainly: the brief's progress bar is a
lower end above 0.55855 or an upper end below 0.63345;
neither is met, and the lower end is far weaker than the
refereed 0.556. Upper end 0.666894 is the brief's allowance
(Oberly–Wierman 2024). Lower end: path counting
`theta(p) <= c_n p^(n+1)` plus the author's own memory-7
automaton Collatz–Wielandt certificate `c_n = O(2.745^n)`
(2172 states, exact arithmetic; same own vector as the
square-lattice SAW pack), with `(3642/10000)*(2745/1000) < 1`
checked exactly. `run.py` prints
`{"interval": ["0.3642", "0.666894"]}` in well under a
second; official evidence checker OK.

Crowding unverified (no GitHub search this iteration); no
upstream proof or PR body read or copied. Prepared, not
submitted upstream.
