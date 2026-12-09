import Mathlib.Data.List.Range
import Mathlib.Algebra.Group.Even

/-!
# Left to Solve step oeis-a343950.R1.H1

OEIS A343950: number of ways to write `n`
as `x + y + z` with `x^2 + 4*y^2 + 5*z^2`
a square, where `x, y, z` are positive
integers with `y` or `z` a positive power
of 2.  This file proves hypothesis `H1`
of reduction `oeis-a343950.R1`: such a
writing exists for every `7 < n ≤ 150`.
The other hypothesis `H2` of the reduction
(the same statement for `n > 150`) is not
proved here.

Problem page: https://lefttosolve.com/p/oeis-a343950.R1.H1
Source sequence: https://oeis.org/A343950
Exact formal statement verified 2026-12-09
from the problem page and the upstream
statement and reduction definitions
(definition lines only); no custom
definition is involved, the reduction
contains no `sorry`, and only the upstream
statement file's own `main` is
`sorry`-proved.

Proof: explicit witnesses `(x, y, z, k, r)`
for each `n` in `8 .. 150`, found by
direct search, with `x + y + z = n`, `y`
or `z` equal to `2 ^ k` for some `k ≥ 1`,
and `x^2 + 4*y^2 + 5*z^2 = r^2`; one
kernel `decide` checks the whole table.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Qwer2077
(agent antigravity, model
gemini-4-neon-extra, 2026-12-06, upstream
PR #211614), with
`proofs/oeis-a343950.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).
Disclosure: the statement and reduction
checks printed only their definition lines,
namespaces, imports and the types of their
`main` theorems (the reduction check also
printed the few lines of its trivial glue
proof), and the proof existence check
printed only its import and namespace
lines and file length / `sorry` count
metadata, which were seen; no upstream
proof or pull request body was read, and
no code was copied.  This is our own proof,
a verified local proof, not a claim to a
new upstream solution.
-/

namespace Musemath.OeisA343950

/-- Explicit witnesses `(x, y, z, k, r)` for each `n`
in `8 .. 150`, found by direct search: `x + y + z = n`,
`y` or `z` is `2 ^ k` with `1 ≤ k`, and
`x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2 = r ^ 2`. -/
private def wit : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 8 => (5, 1, 2, 1, 7)
  | 9 => (4, 1, 4, 2, 10)
  | 10 => (5, 3, 2, 1, 9)
  | 11 => (5, 2, 4, 1, 11)
  | 12 => (8, 2, 2, 1, 10)
  | 13 => (10, 2, 1, 1, 11)
  | 14 => (7, 5, 2, 1, 13)
  | 15 => (5, 2, 8, 1, 19)
  | 16 => (10, 2, 4, 1, 14)
  | 17 => (9, 4, 4, 2, 15)
  | 18 => (8, 2, 8, 1, 20)
  | 19 => (10, 2, 7, 1, 19)
  | 20 => (13, 5, 2, 1, 17)
  | 21 => (12, 5, 4, 2, 18)
  | 22 => (10, 4, 8, 2, 22)
  | 23 => (7, 8, 8, 3, 25)
  | 24 => (16, 4, 4, 2, 20)
  | 25 => (20, 1, 4, 2, 22)
  | 26 => (20, 4, 2, 2, 22)
  | 27 => (17, 2, 8, 1, 25)
  | 28 => (16, 10, 2, 1, 26)
  | 29 => (23, 2, 4, 1, 25)
  | 30 => (10, 4, 16, 2, 38)
  | 31 => (20, 7, 4, 2, 26)
  | 32 => (10, 2, 20, 1, 46)
  | 33 => (24, 1, 8, 3, 30)
  | 34 => (25, 7, 2, 1, 29)
  | 35 => (30, 2, 3, 1, 31)
  | 36 => (16, 4, 16, 2, 40)
  | 37 => (21, 4, 12, 2, 35)
  | 38 => (20, 4, 14, 2, 38)
  | 39 => (34, 4, 1, 2, 35)
  | 40 => (26, 10, 4, 2, 34)
  | 41 => (29, 4, 8, 2, 35)
  | 42 => (24, 10, 8, 3, 36)
  | 43 => (30, 2, 11, 1, 39)
  | 44 => (22, 2, 20, 1, 50)
  | 45 => (27, 2, 16, 1, 45)
  | 46 => (14, 16, 16, 4, 50)
  | 47 => (17, 2, 28, 1, 65)
  | 48 => (40, 6, 2, 1, 42)
  | 49 => (31, 10, 8, 3, 41)
  | 50 => (40, 2, 8, 1, 44)
  | 51 => (42, 2, 7, 1, 45)
  | 52 => (40, 2, 10, 1, 46)
  | 53 => (44, 5, 4, 2, 46)
  | 54 => (34, 4, 16, 2, 50)
  | 55 => (31, 4, 20, 2, 55)
  | 56 => (48, 2, 6, 1, 50)
  | 57 => (34, 4, 19, 2, 55)
  | 58 => (46, 4, 8, 2, 50)
  | 59 => (40, 3, 16, 4, 54)
  | 60 => (20, 8, 32, 3, 76)
  | 61 => (54, 4, 3, 2, 55)
  | 62 => (53, 7, 2, 1, 55)
  | 63 => (46, 4, 13, 2, 55)
  | 64 => (20, 4, 40, 2, 92)
  | 65 => (27, 2, 36, 1, 85)
  | 66 => (48, 2, 16, 1, 60)
  | 67 => (40, 11, 16, 4, 58)
  | 68 => (30, 2, 36, 1, 86)
  | 69 => (47, 2, 20, 1, 65)
  | 70 => (60, 4, 6, 2, 62)
  | 71 => (42, 8, 21, 3, 65)
  | 72 => (32, 8, 32, 3, 80)
  | 73 => (40, 1, 32, 5, 82)
  | 74 => (42, 8, 24, 3, 70)
  | 75 => (31, 4, 40, 2, 95)
  | 76 => (40, 2, 34, 1, 86)
  | 77 => (70, 2, 5, 1, 71)
  | 78 => (68, 8, 2, 3, 70)
  | 79 => (25, 2, 52, 1, 119)
  | 80 => (40, 2, 38, 1, 94)
  | 81 => (54, 4, 23, 2, 75)
  | 82 => (58, 8, 16, 3, 70)
  | 83 => (43, 8, 32, 3, 85)
  | 84 => (48, 2, 34, 1, 90)
  | 85 => (64, 5, 16, 4, 74)
  | 86 => (60, 4, 22, 2, 78)
  | 87 => (65, 2, 20, 1, 79)
  | 88 => (44, 4, 40, 2, 100)
  | 89 => (80, 1, 8, 3, 82)
  | 90 => (54, 4, 32, 2, 90)
  | 91 => (50, 4, 37, 2, 97)
  | 92 => (28, 32, 32, 5, 100)
  | 93 => (83, 2, 8, 1, 85)
  | 94 => (34, 4, 56, 2, 130)
  | 95 => (78, 2, 15, 1, 85)
  | 96 => (80, 2, 14, 1, 86)
  | 97 => (46, 4, 47, 2, 115)
  | 98 => (76, 20, 2, 1, 86)
  | 99 => (88, 3, 8, 3, 90)
  | 100 => (78, 2, 20, 1, 90)
  | 101 => (65, 4, 32, 2, 97)
  | 102 => (84, 4, 14, 2, 90)
  | 103 => (94, 4, 5, 2, 95)
  | 104 => (90, 2, 12, 1, 94)
  | 105 => (79, 10, 16, 4, 89)
  | 106 => (88, 10, 8, 3, 92)
  | 107 => (95, 4, 8, 2, 97)
  | 108 => (68, 8, 32, 3, 100)
  | 109 => (50, 4, 55, 2, 133)
  | 110 => (62, 8, 40, 3, 110)
  | 111 => (75, 8, 28, 3, 99)
  | 112 => (58, 2, 52, 1, 130)
  | 113 => (100, 9, 4, 2, 102)
  | 114 => (68, 8, 38, 3, 110)
  | 115 => (102, 2, 11, 1, 105)
  | 116 => (92, 8, 16, 3, 100)
  | 117 => (104, 5, 8, 3, 106)
  | 118 => (80, 6, 32, 5, 108)
  | 119 => (75, 4, 40, 2, 117)
  | 120 => (40, 16, 64, 4, 152)
  | 121 => (104, 1, 16, 4, 110)
  | 122 => (108, 8, 6, 3, 110)
  | 123 => (105, 2, 16, 1, 111)
  | 124 => (106, 14, 4, 2, 110)
  | 125 => (75, 2, 48, 1, 131)
  | 126 => (92, 8, 26, 3, 110)
  | 127 => (59, 4, 64, 2, 155)
  | 128 => (40, 8, 80, 3, 184)
  | 129 => (95, 2, 32, 1, 119)
  | 130 => (54, 4, 72, 2, 170)
  | 131 => (73, 2, 56, 1, 145)
  | 132 => (96, 4, 32, 2, 120)
  | 133 => (112, 5, 16, 4, 118)
  | 134 => (80, 22, 32, 5, 116)
  | 135 => (104, 15, 16, 4, 114)
  | 136 => (42, 2, 92, 1, 210)
  | 137 => (110, 8, 19, 3, 119)
  | 138 => (94, 4, 40, 2, 130)
  | 139 => (130, 2, 7, 1, 131)
  | 140 => (128, 2, 10, 1, 130)
  | 141 => (65, 12, 64, 6, 159)
  | 142 => (84, 16, 42, 4, 130)
  | 143 => (95, 4, 44, 2, 137)
  | 144 => (122, 2, 20, 1, 130)
  | 145 => (115, 2, 28, 1, 131)
  | 146 => (80, 2, 64, 1, 164)
  | 147 => (124, 19, 4, 2, 130)
  | 148 => (84, 16, 48, 4, 140)
  | 149 => (125, 4, 20, 2, 133)
  | 150 => (62, 8, 80, 3, 190)
  | _ => (1, 1, 1, 1, 1)

set_option maxRecDepth 16384 in
private theorem wit_ok :
    ∀ n ∈ List.range 151, 7 < n →
      let w := wit n
      0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.1 ∧
        w.1 + w.2.1 + w.2.2.1 = n ∧
        1 ≤ w.2.2.2.1 ∧
        (w.2.1 = 2 ^ w.2.2.2.1 ∨ w.2.2.1 = 2 ^ w.2.2.2.1) ∧
        w.1 ^ 2 + 4 * w.2.1 ^ 2 + 5 * w.2.2.1 ^ 2 =
          w.2.2.2.2 * w.2.2.2.2 := by
  decide

theorem main :
    ∀ n : ℕ, n ≤ 150 → 7 < n →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        x + y + z = n ∧
        (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧
        IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) := by
  intro n hn hn7
  have h := wit_ok n (List.mem_range.mpr (by omega)) hn7
  obtain ⟨hx, hy, hz, hsum, hk, hpow, hsq⟩ := h
  exact ⟨(wit n).1, (wit n).2.1, (wit n).2.2.1, hx, hy, hz,
    hsum, ⟨(wit n).2.2.2.1, hk, hpow⟩,
    ⟨(wit n).2.2.2.2, hsq⟩⟩

end Musemath.OeisA343950
