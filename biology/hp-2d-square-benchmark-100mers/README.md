# S85 fold with exactly 48 H-H contacts (explicitly non-progress)

The brief's quantity is the integer number C of H-H contacts of an
explicit fold (energy E = -C), with progress targets C >= 49 for
S100a, C >= 51 for S100b, or C >= 54 for S85; best known folds have
C = 48, 50, 53 respectively. This submission exhibits a fold of

S85 = HHHHPPPPHHHHHHHHHHHHPPPPPPHHHHHHHHHHHHPPPHHHHHHHHHHHHPPPHHHHHHHHHHHHPPPHPPHHPPHHPPHPH

with C = 48 exactly (E = -48). This is explicitly non-progress: it
is below the best known S85 value 53 and below the progress target
54. [48, 48] is the exact contact count of this one fold, not a
bound on the optimum for any sequence.

The fold is given as absolute coordinates in run.py; equivalently,
starting at (5, 0), the move string (R/L/U/D = +x/-x/+y/-y) is

RRRRRULLLLLULUULDDLLDLUURRUURRRDDRDRRRRULLLULURRDRUURULLDLLURUURDRURULLULDLLDRDLDDLL

run.py verifies exactly, in integer arithmetic: 85 residues, all
coordinates distinct (self-avoiding), consecutive residues at
Manhattan distance 1, and a direct count over all pairs j >= i+2 of
H-H pairs at Manhattan distance 1, giving exactly 48. There is no
approximation or error term: the count is a finite exact enumeration
of the exhibited fold, so the interval [48, 48] is exact for this
fold's contact count.

How the fold was found (heuristic only, nothing claimed from the
search): own simulated-annealing code over self-avoiding walks with
pull, pivot, corner-flip and end moves, snake initialisation,
several seeds/schedules (about 60M moves total for S85), best 48;
reheating from the best fold found nothing above 48. No optimality
or lower-bound claim is made.

Duplicate disclosure: 6 open PRs (#14, #199, #473, #600, #921,
#976), 6 submitted recently at lease time; handoff/review bodies
not read or used, no upstream code read or copied, no Builds-on
claimed. Open work may already certify folds at or above the best
known values. Route: desk next re-dealt only skip-list problems
across 8 bounded attempts; leased by explicit id after a
12-candidate crowding scout.
