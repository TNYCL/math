"""Count affine classes independently by Burnside's lemma."""

import argparse
import json
from collections import Counter
from math import comb, gcd, isqrt
from pathlib import Path


def orbit_count(prime, weight):
    # Birim dönüşüm tüm kümeleri sabit bırakır. Sıfırdan farklı ötelemeler
    # p uzunluklu tek çevrim olduklarından bu boydaki kümeleri sabitlemez.
    assert 0 < weight < prime
    total = comb(prime, weight)
    for order in range(2, prime):
        if (prime - 1) % order:
            continue
        phi = sum(gcd(i, order) == 1 for i in range(1, order))
        # Diğer dönüşümlerde bir sabit nokta ve eş uzunluklu çevrimler vardır.
        for fixed in [0, 1]:
            if (weight - fixed) % order == 0:
                total += (
                    prime * phi * comb((prime - 1) // order, (weight - fixed) // order)
                )
    count, remainder = divmod(total, prime * (prime - 1))
    assert not remainder
    return count


def check_file(filename, prime, first_row=3):
    data = list(map(json.loads, filename.read_text().splitlines()))
    expected = {
        (n, m)
        for n in range(first_row, prime // 3 + 1)
        for m in range(n, prime - 2 * n + 1)
    }
    found = Counter((r["n"], r["m"]) for r in data)
    assert found == Counter(expected), (prime, found.keys() ^ expected)
    for record in data:
        assert record["status"] == "UNSAT" and record["p"] == prime
        x = min(record["m"], prime + 4 - record["m"] - record["n"])
        assert record["x"] == x and record["classes"] == orbit_count(prime, x)
    return len(data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--directory", type=Path, default=Path("certificates"))
    parser.add_argument("--prefix", default="exhaustive")
    parser.add_argument("--limit", type=int, default=37)
    args = parser.parse_args()
    total = 0
    for p in range(11, args.limit + 1):
        if all(p % i for i in range(2, isqrt(p) + 1)):
            total += check_file(args.directory / f"{args.prefix}-{p}.jsonl", p)
    print(f"{total} size triples. All expected sizes and affine class counts match.")


if __name__ == "__main__":
    main()
