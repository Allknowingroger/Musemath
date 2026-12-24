# firing-squad-five-states — subcases (non-progress)

Explicitly non-progress Lean subcases under own explicit
cellular-automaton definitions: cell i is quiescent at
every time t < i; length-n and length-m (n < m) evolutions
agree at cell i < n while i + t + 2 < 2n; hence any rule
synchronising every length n ≥ 2 for the first time at
time T satisfies T ≥ 2n − 2, so 2n − 2 is the minimum
possible synchronisation time; at least three states are
necessary. Annealed search over 5-state rule tables for
n = 2..12 found no synchronising rule. Existence of a
five-state minimal-time solution is untouched. Crowding
unverified; nothing submitted upstream.
