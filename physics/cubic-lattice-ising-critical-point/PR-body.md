Physics result: cubic-lattice-ising-critical-point

Certified enclosure `0.2123 <= K_c <= 0.2528` (evidence pack
`evidence/physics/cubic-lattice-ising-critical-point/Allknowingroger-1/`).

Not progress, stated plainly: the brief's progress bar is a
lower end above 0.2164203058 or an upper end below
0.2293910295; neither is met. Upper end 0.2528 is the brief's
allowance (Fröhlich–Simon–Spencer 1976). Lower end: Fisher
`tanh(K_c) >= 1/mu_3` plus an own memory-7 automaton
Collatz–Wielandt certificate `mu_3 <= 10000/2092` (81390
states, exact integer arithmetic; same own vector as the
cubic bond-percolation pack), and an exact rational Taylor
bound `tanh(0.2123) < 2092/10000`. `run.py` prints
`{"interval": ["0.2123", "0.2528"]}` in about a second;
official evidence checker OK.

Crowding unverified (no GitHub search this iteration); no
upstream proof or PR body read or copied. Prepared, not
submitted upstream.
