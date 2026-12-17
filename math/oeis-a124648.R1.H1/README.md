# oeis-a124648.R1.H1 — subcases (explicitly non-progress)

Target H1: ∃ K, ∀ k ≥ K, 2 * (bases k).card < 2 ^ k, where bases k =
{n ∈ [100^k, 100^(k+1)) : n^i zeroless for i = 1..6}.

Proved in `A124648Subcases.lean` (sorry-free, standard axioms only,
kernel `decide`, no `native_decide`): (bases 0).card = 10,
(bases 1).card = 16, three explicit elements of bases 2, hence the
inequality fails for k = 0, 1, 2 and any such K satisfies K ≥ 3.

Existence of K untouched. Explicitly non-progress. Crowding
unverified (desk metadata carries no open-PR count); handoff/review
bodies not read or used; independently written.
