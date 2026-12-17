Math result: oeis-a033919.R1.H2 (subcases, explicitly non-progress)

Sorry-free Lean (standard axioms [propext, Classical.choice,
Quot.sound], no native_decide): finite range k < 300, k % 4 = 3
(75 values) by explicit witness table with norm_num prime
certificates (largest witness prime 287 + 2^29 = 536871199; plain
kernel decide on it OOM'd in a preliminary test, disclosed;
range reduced from k < 1000 after 250-goal norm_num check
>8 min, disclosed), plus
mod-4 observations: m = 0 impossible for k > 3, m = 1 gives
1 mod 4, m ≥ 2 gives 3 mod 4.

Full range k < 78557 untouched; explicitly non-progress.
Crowding unverified (no open-PR count in desk metadata;
othersWorking 1 at lease); handoffs not read or used;
independently written. Nothing submitted upstream.

Disclosure: plain kernel `decide` on 536871199 was OOM-killed in
a preliminary test; range reduced from `k < 1000` after the
250-goal `norm_num` table check exceeded 8 minutes under CPU
throttling (killed, not completed). othersWorking was 1 at lease.
A scout release for a068192 returned ok=None, disclosed.

Prepared only — not submitted upstream.
