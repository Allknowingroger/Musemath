# spin-two-heisenberg-chain-haldane-gap: certified enclosure

Problem: https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap

Claim: `0 <= Delta <= 5/3`, where `Delta = liminf Delta(L)` over even
`L` and `Delta(L) = E1(L) - E0(L)` is the gap of
`H_L = sum_i S_i . S_{i+1}` on the periodic ring, spin 2, `J = 1`.

Scope, stated plainly: this is a proved finite upper end with the
brief's allowed lower end `0`.  It is **not** progress on the Haldane
question: the brief's progress criterion is a positive lower end, and
none is claimed here.  The numerical gap is about `0.09`, so `5/3` is
a crude bound; what is certified is that the upper end is proved by an
explicit trial-state argument, as the verification contract requires,
rather than taken from an allowance.

## Trial state

Fix even `L >= 6`.  The ring is bipartite with equal sublattices and
all couplings are antiferromagnetic between the sublattices, so by the
Lieb-Mattis theorem the ground state `|0>` of `H_L` is unique and a
total-spin singlet.  (E. Lieb and D. Mattis, J. Math. Phys. 3, 749
(1962).)

Take the trial state `|psi> = S^z_0 |0>`.  Rotations act trivially on
the singlet `|0>`, so expectations in `|0>` are isotropic:
`<S^z_0> = 0`, hence `<0|psi> = 0`; and
`< (S^z_0)^2 > = <S_0^2>/3 = 6/3 = 2`, so `|psi>` is nonzero.
By uniqueness of the ground state and the variational principle,

    E1(L) <= <psi|H_L|psi> / <psi|psi>.

The numerator excess is a double commutator:

    <psi|(H_L - E0(L))|psi> = (1/2) < [S^z_0, [H_L, S^z_0]] >.

Only the two bonds incident to site `0` contribute.  For one bond,
`run.py` verifies in exact arithmetic over `Q(i, sqrt(6))` the
two-site identity

    [S^z (x) I, [S.S, S^z (x) I]] = -(Sx (x) Sx + Sy (x) Sy),

together with the spin-2 commutation relations and `S^2 = 6 I` used to
build the operators.  Hence

    <psi|(H_L - E0(L))|psi>
      = -(1/2) sum_{j = +/-1} <Sx_0 Sx_j + Sy_0 Sy_j>.

Isotropy gives `<Sx_0 Sx_j> = <Sy_0 Sy_j> = <Sz_0 Sz_j>
= <S_0 . S_j>/3`, and translation invariance (the unique ground state
is a translation eigenvector) gives `<S_0 . S_j> = E0(L)/L` for both
neighbours.  Therefore

    Delta(L) <= <psi|(H_L - E0(L))|psi> / 2 = -(1/3) E0(L)/L.

## Ground-state energy density bound

Write `H_L = (1/2) sum_i h_i` with
`h_i = S_{i-1}.S_i + S_i.S_{i+1} = S_i . T`, `T = S_{i-1} + S_{i+1}`
(each bond occurs in exactly two `h_i`).  By angular-momentum
addition `T` has total spin `t in {0,1,2,3,4}` and `S_i + T` has total
spin `f` with `|t-2| <= f <= t+2`, so

    h_i = ((S_i+T)^2 - S_i^2 - T^2)/2
        = (f(f+1) - 6 - t(t+1))/2 >= -10,

the last step being the finite table `run.py` checks exactly
(the minimum `-10` occurs at `t = 4`, `f = 2`).  Thus
`E0(L) >= (1/2) L (-10) = -5L`, i.e. `E0(L)/L >= -5`, and

    Delta(L) <= 5/3   for every even L >= 6.

Taking `liminf` gives `Delta <= 5/3`.  Also `Delta(L) > 0` for each
`L` (distinct eigenvalues), so `Delta >= 0`.

## What run.py checks

Exact arithmetic only (`fractions.Fraction`, elements of
`Q(i, sqrt(6))` as 4-tuples; no floating point): the spin-2
commutation relations, `S^2 = 6 I`, the two-site double-commutator
identity above as `25 x 25` matrices, and the angular-momentum table
giving `h_i >= -10`.  It then prints `{"interval": ["0", "5/3"]}`.
The remaining steps (Lieb-Mattis uniqueness/singlet, isotropy,
translation invariance, variational principle) are the analytic
argument above, for the reviewer to read.

Disclosure: prepared from the local clone's brief; no GitHub calls were
made this iteration, so competing open PRs / crowding are unverified.
No upstream proof, PR or reduction body was read or copied; the
argument is the standard local-operator (sum-rule) variational bound
combined with a three-site Anderson-type cluster bound.
