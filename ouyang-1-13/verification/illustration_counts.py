"""Raporun üç sabit tablosunda her silme fonksiyonunu tek tek dener.

Buradaki yöntem, etkileşimli sayfadaki kısmi kümeleri birleştiren hesaptan
farklıdır. Bu küçük deney ana teoremin ispatında kullanılmaz.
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
        raise ValueError("Silme sayısı uyuşmuyor.")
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
        print(f"p={prime}  silme fonksiyonu={sum(counts.values())}  dağılım={counts}")


if __name__ == "__main__":
    main()
