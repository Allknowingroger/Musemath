# Minimizer density (w,k)=(3,4): explicit forward scheme, density 7143/16384 — non-progress

Explicit (3,4)-forward scheme over the DNA alphabet (σ=4): `run.py` embeds
the full lookup table f : {0,1,2,3}^6 → {0,1,2} (4096 entries, base-4
lexicographic order), enumerates all 4^7 = 16384 strings S, verifies the
forward condition f(S[:6]) ≤ f(S[1:]) + 1 for every S, and counts charged
contexts exactly: **7143**, so the density is exactly **7143/16384 ≈ 0.4360**.

**Explicitly non-progress / duplicate-disclosed.** The Kille et al. lower
bound is g_4(3,4) = 439/1024 = 7024/16384 ≈ 0.4287; this scheme is 119
charged contexts (about 1.7%) above the bound, so it does not attain the
bound and settles nothing. The problem is crowded (7 open PRs at lease
time: #41, #96, #293, #407, #423, #448, #622); no upstream code, handoff
or review bodies were read or used, and no Builds-on is claimed.

Method (heuristic only; the certificate is the exact enumeration in
run.py): simulated annealing over the 4096 labels (objective: maximise
uncharged shift edges, penalise forward-condition violations), then
iterated local search with greedy coordinate ascent. A lexicographic
minimizer baseline gives 8789 charged contexts; annealing reached 7184,
ILS 7143. Bounded attempts did not reach 7024.

Claim: interval ["7143/16384", "7143/16384"], the exact density of this
explicit scheme — not a bound on the optimum.
