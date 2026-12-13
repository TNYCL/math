"""Check the energy bound and cyclic class counts independently of the search."""

from argparse import ArgumentParser
from collections import Counter
from json import loads
from math import comb
from pathlib import Path


def run_count(p, x, runs):
    # Bir başlangıç işaretleyip birler ve sıfırlar için iki pozitif ayrışım seçeriz.
    # İşareti kaldırmak her sınıfı tam olarak 'runs' kez saymayı giderir.
    count, remainder = divmod(comb(x - 1, runs - 1) * comb(p - x - 1, runs - 1), runs)
    assert not remainder
    return count


def limit_for(n, x):
    total = n * (x - 1)
    slots = x + n - 4
    small, high = divmod(total, slots)
    pairs = (slots - high) * comb(small, 2) + high * comb(small + 1, 2)
    low = next(r for r in range(x) if r * comb(n, 2) >= pairs)
    return min(n - 2, x - low)


def check_file(path, p):
    plans = {}
    for n in range(6, p // 3 + 1):
        for m in range(n, p - 2 * n + 1):
            x = min(m, p + 4 - m - n)
            if x <= (n - 2) ** 2:
                plans[n, m] = (x, limit_for(n, x))
    counts = {}
    data = list(map(loads, path.read_text().splitlines()))
    assert Counter((r["n"], r["m"]) for r in data) == Counter(plans.keys())
    for row in data:
        assert row["p"] == p and row["status"] == "UNSAT"
        x, limit = plans[row["n"], row["m"]]
        assert row["x"] == x and row["limit"] == limit
        top = max(k for a, k in plans.values() if a == x)
        assert row["counts"] == [run_count(p, x, i) for i in range(1, top + 1)]
        assert len(row["maxima"]) == top and all(
            j <= i for i, j in zip(row["counts"], row["maxima"])
        )
        assert row["eligible"] <= sum(row["maxima"][:limit])
        counts[x] = sum(row["counts"])
    print(f"p={p}  {len(data)} sizes, {sum(counts.values()):,} cyclic classes")
    return len(data)


def main():
    parser = ArgumentParser()
    parser.add_argument("--directory", type=Path, default=Path("certificates"))
    parser.add_argument("primes", type=int, nargs="*")
    args = parser.parse_args()
    files = [args.directory / f"frontier-{p}.jsonl" for p in args.primes] or sorted(
        args.directory.glob("frontier-*.jsonl")
    )
    assert files
    print(
        "Total", sum(check_file(path, int(path.stem.split("-")[-1])) for path in files)
    )


if __name__ == "__main__":
    main()
