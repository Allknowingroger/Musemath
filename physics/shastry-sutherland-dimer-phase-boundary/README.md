# Shastry–Sutherland dimer-phase boundary — certified [1/2, 1], non-progress

Quantity: `g_d = sup{g >= 0 : e_0(g) = -3/8}` for the spin-1/2
Shastry–Sutherland model with dimer coupling 1 and square-bond
coupling `g`, `e_0(g)` the ground-state energy per site in the
thermodynamic limit. The product of singlets on all dimers is an
exact eigenstate for every `g` with energy `-3/8` per site, so
`e_0(g) <= -3/8`, and `e_0` is concave, so the dimer phase is
`[0, g_d]`.

## Claim

`g_d ∈ [1/2, 1]`, explicitly **non-progress**: progress means a
lower end above 0.63 or an upper end below 0.7050 (published
rigorous bounds 0.5914 and 0.7050). Neither holds here.

Both ends are the brief's explicitly allowed cited ends:

- Lower end `1/2`: Shastry and Sutherland (1981) proved
  `g_d >= 1/2`. Cited, not proved here.
- Upper end `1`: the Néel product state has energy `1/8 - g/2` per
  site, below `-3/8` for `g > 1`, as stated in the brief. The
  arithmetic is checked exactly in `run.py`: square bonds join
  opposite sublattices (`<S_i·S_j> = -1/4`, two per site, giving
  `-g/2`), dimer diagonals join equal sublattices
  (`<S_i·S_j> = +1/4`, half a dimer per site, giving `+1/8`), and
  `1/8 - g/2 = -3/8` exactly at `g = 1`.

## Own weaker checks

`run.py` verifies exactly, with rational arithmetic:

- singlet dimer bond energy `-3/4`, i.e. `-3/8` per site;
- the Néel energy crossing above;
- a finite two-dimer cluster: dimers `(0,1)`, `(2,3)` with the four
  cross bonds, `H = S0·S1 + S2·S3 + g·(S0+S1)·(S2+S3)`, has the
  singlet product as an exact eigenvector with eigenvalue `-3/2`
  for every `g`, because the cross term annihilates it (exact
  rational 16×16 matrices). This is the local cancellation behind
  the dimer product being an exact eigenstate; it does **not** prove
  it is the ground state for any `g > 0`, and no lower bound on
  `g_d` beyond the cited `1/2` is claimed from it.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).
