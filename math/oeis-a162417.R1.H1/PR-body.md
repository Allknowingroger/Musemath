# Math result: oeis-a162417.R1.H1 (full proof of H1)

H1: ∀ n p q, 2 ≤ n ≤ 100 → IsGreatest {r prime, r < n^2} p →
IsLeast {r prime, p < r} q → q - p < 2 * n.
Proved in full by an explicit certificate table (n = 2..100: p, q)
checked by kernel `decide`, with a proved soundness lemma
(IsGreatest/IsLeast force p, q to the table values; own
trial-division primality test proved sound and complete; no prime
strictly between p and q).  No `native_decide`, sorry-free, standard
axioms only [propext, Classical.choice, Quot.sound].

Independently written.  Crowding unverified (othersWorking 0 at
lease; desk metadata has no open-PR count); handoffs/reviews not
read or used.  Nothing submitted upstream (no fork exists; a verified full proof would go upstream per policy once a submission route exists).

Disclosure: `List.mem_range'` is now existential with a step
argument (first compile failed on omega/simp forms, fixed);
projections needed explicit `change`; `push_neg` deprecation
replaced by `push Not`. Import `Mathlib.Tactic`. A verified full
proof would go upstream per policy, but no fork exists, so it is
held in Musemath only; no fork or PR attempted.

Prepared only — not submitted upstream.
