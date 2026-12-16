#!/usr/bin/env python3
"""Explicit quaternary edit-distance code: n=6, d>=4, 27 words.

The interval printed is the exact size of this explicit code, i.e. a
certified lower bound E_4(6,4) >= 27.  It is explicitly NON-PROGRESS:
the brief records 30 <= E_4(6,4) <= 32, with progress at 31 words.
Verification is exact: Levenshtein distance (unit-cost insertion,
deletion, substitution) for every pair by integer dynamic programming.
No floating point is used.
"""
import json

CODE = [
    "AAAACC", "AACCAA", "AATTGG", "ACATAT", "ACGCGC", "AGGTCA",
    "ATGAAG", "CAGCCG", "CCAAGG", "CCCCTT", "CCGGAA", "CCTTCC",
    "CTCACA", "CTGTGT", "GAACGT", "GAGTAC", "GGAAAA", "GGCCCC",
    "GGGGGG", "GGTTTT", "TAGAGA", "TATCTC", "TCGTTG", "TTAATT",
    "TTCCGG", "TTGGCC", "TTTTAA",
]
N, D = 6, 4


def edit_distance(a, b):
    # Exact Levenshtein DP, unit costs.
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(prev[j] + 1,          # deletion
                           cur[j - 1] + 1,       # insertion
                           prev[j - 1] + (ca != cb)))  # substitution
        prev = cur
    return prev[-1]


def main():
    assert len(set(CODE)) == len(CODE), "codewords not distinct"
    assert all(len(w) == N and set(w) <= set("ACGT") for w in CODE)
    dmin = min(edit_distance(a, b)
               for i, a in enumerate(CODE) for b in CODE[i + 1:])
    assert dmin >= D, f"minimum edit distance {dmin} < {D}"
    print(f"n={N} d>={D} size={len(CODE)} min_edit_distance={dmin}")
    print(json.dumps({"interval": [str(len(CODE)), str(len(CODE))]}))


if __name__ == "__main__":
    main()
