# Explicit fold of S85 with exactly 48 H-H contacts (non-progress).
# Sequence and energy definition are exactly as in the brief.
import json

SEQ = "HHHHPPPPHHHHHHHHHHHHPPPPPPHHHHHHHHHHHHPPPHHHHHHHHHHHHPPPHHHHHHHHHHHHPPPHPPHHPPHHPPHPH"  # S85
COORDS = [(5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (5, 2), (4, 2), (4, 3), (4, 4), (3, 4), (3, 3), (3, 2), (2, 2), (1, 2), (1, 1), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (5, 5), (5, 4), (5, 3), (6, 3), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (10, 3), (9, 3), (8, 3), (7, 3), (7, 4), (6, 4), (6, 5), (7, 5), (8, 5), (8, 4), (9, 4), (9, 5), (9, 6), (10, 6), (10, 7), (9, 7), (8, 7), (8, 6), (7, 6), (6, 6), (6, 7), (7, 7), (7, 8), (7, 9), (8, 9), (8, 8), (9, 8), (9, 9), (10, 9), (10, 10), (9, 10), (8, 10), (8, 11), (7, 11), (7, 10), (6, 10), (5, 10), (5, 9), (6, 9), (6, 8), (5, 8), (5, 7), (5, 6), (4, 6), (3, 6)]

def main():
    assert len(SEQ) == 85 and len(COORDS) == 85
    assert len(set(COORDS)) == 85, "not self-avoiding"
    for i in range(84):
        d = abs(COORDS[i][0]-COORDS[i+1][0]) + abs(COORDS[i][1]-COORDS[i+1][1])
        assert d == 1, ("bond", i)
    contacts = 0
    for i in range(85):
        for j in range(i+2, 85):
            if SEQ[i] == SEQ[j] == "H" and \
               abs(COORDS[i][0]-COORDS[j][0]) + abs(COORDS[i][1]-COORDS[j][1]) == 1:
                contacts += 1
    assert contacts == 48, contacts
    print("S85 fold: 85 residues, self-avoiding, H-H contacts =", contacts,
          "energy =", -contacts)
    print(json.dumps({"interval": [str(contacts), str(contacts)]}))

if __name__ == "__main__":
    main()
