# SAIRS: Bendixson certificate on an explicit parameter box (not claimed as progress)

**Not claimed as new progress.** This certifies global stability of the
endemic equilibrium on one explicit, tiny, positive-volume parameter box
inside `beta_A >= delta_I`, `R0 > 1`, in an easy regime (large `mu`,
`gamma`). That is the *form* of certificate the brief counts, but the box
volume is only `1/3906250000000`, the regime is far from the hard part of
Conjecture 15, and the problem is crowded: 9 open PRs (#33, #200, #201,
#218, #389, #515, #769, #813, #989) already exist, which may certify this
or much larger regions. Duplicate-disclosed; handoff/review bodies were
not read or used, no upstream code was read or copied, and no Builds-on is
claimed. Conjecture 15 in general remains open.

## Claim semantics

`claim.json` is `{"interval": ["1/3906250000000", "1/3906250000000"]}`:
the exact volume of the certified parameter box below (a point interval
for that volume, not a bound on any threshold). The box, every parameter
ranging over a non-degenerate rational interval:

```
mu     in [899/100, 901/100]     nu     in [99/100, 101/100]
gamma  in [899/10, 901/10]       alpha  in [99/100, 101/100]
delta_A in [99/100, 101/100]     delta_I in [99/100, 101/100]
beta_A in [1199/100, 1201/100]   beta_I in [99/100, 101/100]
```

Uniformly on the box: `beta_A >= 1199/100 > 101/100 >= delta_I`, and
`R0 > 3992515637/3688440824 > 1.082 > 1` (each factor of the brief's `R0`
formula bounded in its monotone direction; exact in `run.py`). By the
brief (Ottaviano–Sensi–Sottile), for `R0 > 1` there is a unique endemic
equilibrium in the interior of the simplex, plus the disease-free
equilibrium on the boundary `A = I = 0`.

## Reduced system and Bendixson bound

With `R = 1 - S - A - I`, `B = beta_A A + beta_I I`,
`dA = alpha + delta_A + mu`, `dI = delta_I + mu`:

```
S' = mu + gamma - (mu+nu+gamma) S - gamma A - gamma I - B S
A' = B S - dA A
I' = alpha A - dI I
```

The simplex `S,A,I >= 0`, `S+A+I <= 1` is forward invariant (on `S=0`,
`S' = mu + gamma R > 0`; on `A=0`, `A' = beta_I I S >= 0`; on `I=0`,
`I' = alpha A >= 0`; on `R=0`, `R' = delta_A A + delta_I I + nu S >= 0`).
Its interior `D` is open and convex, hence simply connected.

Take `P = I` in the Li–Muldowney Bendixson criterion, with the
`L`-infinity logarithmic norm. `run.py` verifies as exact polynomial
identities the Jacobian, the second additive compound `J^[2]` (basis
`e1^e2, e1^e3, e2^e3`), the off-diagonal signs on the simplex
(`M12 = beta_I S >= 0`, `M13 = gamma + beta_I S > 0`, `M21 = alpha > 0`,
`M23 = -(gamma + beta_A S) < 0`, `M31 = 0`, `M32 = B >= 0`), and the row
sums (note `gamma` cancels in rows 1 and 2):

```
row1 = -(mu+nu+dA) - B + (beta_A + 2 beta_I) S
row2 = -(mu+nu+dI) - B + alpha + beta_A S
row3 = beta_A S - dA - dI + B
```

On the simplex (`B >= 0`, `S <= 1`, and
`beta_A S + B = beta_A (S+A) + beta_I I <= beta_A (S+A+I) <= beta_A`
since `beta_I <= beta_A`), uniformly on the parameter box:

```
row1 <= -(mu+nu+dA) + beta_A + 2 beta_I <= -173/25  = -6.92
row2 <= -(mu+nu+dI) + alpha + beta_A    <= -347/50  = -6.94
row3 <= beta_A - dA - dI                <= -447/50  = -8.94
```

so `mu_inf(J^[2]) <= -6` on the whole simplex, uniformly on the box
(exact rational bounds in `run.py`).

## Compact absorbing set in the interior

For initial data in the simplex with `A + I > 0`, every trajectory
eventually enters and stays in

```
K = simplex ∩ {S >= 2/5, A >= 1/20000, I >= 1/500000, R >= 1/300},
```

compact and contained in `D`. All numerical inequalities below are
verified exactly in `run.py`, uniformly on the box.

- *S recovery.* While `A+I <= 1/100`, `B <= beta_A/100`, so
  `S' >= C - K S` with `C = 978689/10000`, `K = 2503/25 > 100`.
  Hence `S` reaches `24/25` within time `1/20` from any `S >= 0`
  (`S >= (C/K)(1-exp(-K/20)) > 24/25`, using `exp(-5) < 1/100`), and
  `S >= 24/25` is a barrier while `A+I <= 1/100` (`C - 24K/25 > 0`).
- *Persistence.* Let `u = A + I/20`. While `S >= 24/25`,
  `u' >= (11/25)(A+I) >= (11/25) u` (coefficient bounds in `run.py`);
  always `u' >= -12 u`. So `A+I` cannot stay `<= 1/100` forever: after
  the recovery time `u` would grow exponentially while `u <= A+I <=
  1/100`. Thus some `t*` has `A+I > 1/100`, i.e. `u(t*) > 1/2000`, and
  thereafter `u >= 1/4000`: at a first downward crossing `t1` of
  `1/4000`, either `A+I > 1/100` somewhere in `[t1-1/20, t1]`, giving
  `u(t1) > (1/2000) exp(-12/20) > 1/4000` (since `exp(-3/5) > 1/2`), or
  `A+I <= 1/100` throughout that interval, giving `S(t1) >= 24/25` by
  recovery and `u'(t1) >= (11/25) u(t1) > 0`, contradicting a downward
  crossing.
- *Barriers.* `S' >= mu - (beta_A+mu+nu) S` (using `gamma R >= 0`,
  `B <= beta_A`), positive at `S = 2/5`, so eventually `S >= 2/5`
  permanently. Then `R' >= nu (2/5) - (gamma+mu) R`, positive at
  `R = 1/300`, so eventually `R >= 1/300`. Once `u >= 1/4000` and
  `S >= 2/5`: if `A <= 1/20000` then `I >= 20(u-A) >= 1/250` and
  `A' >= beta_I (2/5)(1/250) - dA/20000 > 0`, so eventually
  `A >= 1/20000`; then `I' >= alpha/20000 - dI I`, positive at
  `I = 1/500000`, so eventually `I >= 1/500000`.

## Conclusion

On the box, the endemic equilibrium is the unique equilibrium in the
simply connected `D`, `K ⊂ D` is a compact absorbing set for all
initial data with `A+I > 0`, and `mu_inf(P_f P^{-1} + P J^[2] P^{-1})
= mu_inf(J^[2]) <= -6 < 0` on `K` with `P = I`. By the Li–Muldowney
geometric Bendixson criterion (the certificate form suggested in the
brief), the endemic equilibrium is globally asymptotically stable for
initial data in the simplex with `A+I > 0`, uniformly for parameters in
the box. This is a tiny easy-regime box only; it does not address
Conjecture 15 beyond it and is not claimed as progress over the open
work disclosed above.

`run.py` is standard-library only, exact rational arithmetic throughout,
and runs in well under a second.
