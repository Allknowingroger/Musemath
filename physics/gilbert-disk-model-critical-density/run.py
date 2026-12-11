#!/usr/bin/env python3
"""Certify lambda_c <= 2.173 for the Gilbert disk model.

Coupling (see README.md): triangular lattice of side 1; a bond is open
when the disk of radius 1/4 about its midpoint contains a Poisson point.
Those disks are disjoint, so bonds are independent with
q = 1 - exp(-lambda*pi/16).  Adjacent open bonds give Poisson points at
distance at most 1/2 + 1/4 + 1/4 = 1.  Hence Gilbert percolation occurs
whenever q exceeds the triangular-lattice bond threshold
2*sin(pi/18).  This script verifies that strict inequality at
lambda = 2173/1000 in interval arithmetic.  The lower endpoint is the
published Kong-Yeh bound 0.7698.
"""
import json
from mpmath import iv

iv.dps = 50
lam = iv.mpf(2173) / 1000
q = 1 - iv.exp(-lam * iv.pi / 16)
pc_triangular_bond = 2 * iv.sin(iv.pi / 18)
margin = q - pc_triangular_bond
assert margin.a > 0, margin
print(json.dumps({"interval": ["0.7698", "2.173"]}))
