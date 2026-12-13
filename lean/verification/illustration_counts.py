"""Enumerate every deletion function for the three fixed examples.

This method is independent of the partial-union algorithm in the interactive
table. The small experiment plays no role in the proof of the theorem.
"""

from collections import Counter
from functools import reduce
from itertools import product
from operator import or_


def histogram(prime, columns, rows):
    choices = []
    for row in rows:
        masks = []
        for removed in columns:
            mask = 0
            for col in columns:
                if col != removed:
                    mask |= 1 << ((col + row) % prime)
            masks.append(mask)
        choices.append(masks)
    counts = Counter(reduce(or_, items, 0).bit_count() for items in product(*choices))
    if sum(counts.values()) != len(columns) ** len(rows):
        raise ValueError("Deletion count mismatch.")
    return dict(sorted(counts.items()))


def main():
    cases = [
        (13, list(range(5)), list(range(4)), {6: 38, 7: 236, 8: 351}),
        (
            17,
            [0, 5, *range(10, 17)],
            [0, *range(16, 10, -1)],
            {12: 1, 13: 202, 14: 11009, 15: 190456, 16: 1325553, 17: 3255748},
        ),
        (5, list(range(4)), [], {0: 1}),
    ]
    for prime, columns, rows, expected in cases:
        counts = histogram(prime, columns, rows)
        if counts != expected:
            raise ValueError((prime, counts, expected))
        print(
            f"p={prime}  deletion functions={sum(counts.values())}  distribution={counts}"
        )


if __name__ == "__main__":
    main()
