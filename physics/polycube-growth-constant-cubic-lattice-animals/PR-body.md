Physics result: polycube-growth-constant-cubic-lattice-animals

Certified enclosure [6.8026, 9.3835] for lambda_3.

Lower end: overlap concatenation A_3(m)^2 <= A_3(2m-1) (lexicographic
largest/smallest cell identified; split point is the m-th cell, so the
map is injective), iterated to lambda_3 >= A_3(m)^(1/(m-1)).
With cited A_3(22) = 306405169166373418 (Thompson 2024 via OEIS
A001931, unrefereed; same count the brief uses for its threshold),
exact arithmetic gives lambda_3 > 6.8026. Fallback from refereed
A_3(19): lambda_3 > 6.6526. Method [O1] of Barequet-Ben-Shachar-
Osegueda, EuroCG 2020, whose Table 1 value 6.652636 the brief missed.
Upper end 9.3835 is the refereed Barequet-Shalah bound allowed by the
statement. run.py verifies both integer inequalities exactly.
