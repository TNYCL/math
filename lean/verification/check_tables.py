"""Check integer certificates and coverage directly from the Lean files.

This is an optional cross-check. It evaluates individual Python integers
instead of using the packed arithmetic of the Lean checker.
"""

import argparse
import re
from collections import Counter
from pathlib import Path

from bounds import Block, groups, primes, sizes, survivors

BUNDLE = re.compile(
    r"^private theorem check\d+_\d+ : Bundle.Safe ⟨⟨([0-9,]+)⟩,\[([^\]]*)\]⟩ :=\n"
    r"  Bundle.verify _\n    \[(.*?)\] \(by decide \+kernel\)$",
    re.MULTILINE | re.DOTALL,
)
CERT = re.compile(r"⟨(-?\d+(?:,-?\d+){6}),\[(.*?)\]⟩", re.DOTALL)
LINE = re.compile(r"⟨(\d+),\.([a-z]+)([^⟩]*)⟩")


def require(test, message):
    if not test:
        raise ValueError(message)


def decode_rules(rows):
    for weight, rule, arguments in LINE.findall(rows):
        parts = arguments.replace("(", "").replace(")", "").split()
        side = {"true": 1, "false": 2}
        if rule in ("move", "slope"):
            parts[0] = side[parts[0]]
        yield (rule, *map(int, parts)), int(weight)


def evaluate(z, averages, extra, rules):
    p, n, x, y, k, q = z.p, z.n, z.x, z.y, z.k, z.q
    s = z.sl
    caps = [z.ch, min(x, p - x), min(y, p - y)]
    totals = [x * y, x * (p - x), y * (p - y)]
    values = [[a * t for t in range(cap + 1)] for cap, a in zip(caps, averages)]
    limit = sum(a * b for a, b in zip(averages, totals))
    cross, left, right = values
    deviations = [[p * i - x * y for i in range(z.ch + 1)]]
    deviations.extend([[totals[j] - p * i for i in range(caps[j] + 1)] for j in (1, 2)])
    _, ux, uy = totals

    def step(j, threshold, amount):
        for i in range(min(threshold, caps[j]) + 1):
            values[j][i] += amount

    cuts = {
        "first": (1, -1, -n),
        "low": (z.sh + 1, -1, -n - k - 2),
        "next": (z.bh, -1, q - p),
        "top": (z.bl - 1, 1, p - q - 1),
        "peak": (z.cl - 1, 1, p - 1),
    }
    require(extra >= 0 and s <= min(caps[1:]), z)
    for key, w in rules:
        tag, *args = key
        require(w >= 0, key)
        if tag in cuts:
            threshold, sign, rhs = cuts[tag]
            require(threshold >= 0, key)
            step(0, threshold, w * sign)
            limit += w * rhs
        elif tag == "move":
            j, i = args
            require(0 <= i and i + 1 < z.cl, key)
            step(j, i, w)
            step(0, i + 1, -w)
            limit -= w * (n + (k if i >= z.sh and i + 1 < z.bl else 0))
        elif tag == "slope":
            j, i, t, d, e, h = args
            a = x if j == 1 else y
            require(a >= 2 and 0 <= t <= i <= a and 0 <= d <= h and 0 <= e <= h, key)
            require(d * a * (a - 1) <= h * (p - 1) * (a - i), key)
            require((d + e) * a * (a - 1) <= h * (p - 1) * (a - t), key)
            step(j, i, d * w)
            step(j, t, e * w)
            step(j, i + t, -h * w)
        elif tag == "square":
            i, j = args
            for column, factor in enumerate((2 * i * j, -i * i, -j * j)):
                for a, v in enumerate(deviations[column]):
                    values[column][a] += w * factor * v * v
            limit += w * ((i * ux) ** 2 + (j * uy) ** 2)
        elif tag == "cube":
            i, j = args
            a = (p - 2 * x) * i
            e = (p - 2 * y) * j
            for column, (second, third) in enumerate(
                ((2 * a * e, 2 * i * j), (a * a, i * i), (e * e, j * j))
            ):
                for t, v in enumerate(deviations[column]):
                    values[column][t] += w * (3 * second - p * third * v) * v * v
            limit += w * (
                p * (i * i * ux**3 + j * j * uy**3)
                - 3 * ((a * ux) ** 2 + (e * uy) ** 2)
                + 2 * (a * ux + e * uy) ** 2
            )
        else:
            raise ValueError(key)
    low_g = min(g + extra * i * i for i, g in enumerate(cross))
    if extra:
        low_x = min(
            left[i] + right[j] - extra * (x - i) * (y - j)
            for i in range(s, len(left))
            for j in range(s, len(right))
        )
        low_y = 0
    else:
        low_x, low_y = min(left[s:]), min(right[s:])
    margin = p * low_g + (p - 1) * (low_x + low_y) - limit - extra * x * y
    return margin, (low_g, low_x, low_y)


def read_bank(path, p, stats):
    content = path.read_text(encoding="utf-8")
    bank = {}
    matches = BUNDLE.findall(content)
    require(len(matches) == content.count("private theorem "), path)
    for header, boxes, bodies in matches:
        prime, n, x, y, q, k = map(int, header.split(","))
        require(prime == p and y == p + 4 - x - n and q == (3 if k == 2 else 1), header)
        windows = re.findall(r"⟨([0-9,]+)⟩", boxes)
        records = CERT.findall(bodies)
        require(len(windows) == len(records) > 0, header)
        parsed = []
        for numbers, (coefficients, rows) in zip(windows, records):
            z = Block(p, n, x, k, *map(int, numbers.split(",")))
            data = list(map(int, coefficients.split(",")))
            rules = list(decode_rules(rows))
            require(len(rules) == rows.count("⟨"), z)
            margin, lows = evaluate(z, data[:3], data[3], rules)
            require(lows == tuple(data[4:]) and margin > 0, (z, lows, margin))
            stats["windows"] += 1
            stats["weights"] += len(rules)
            stats["energy"] += int(data[3] > 0)
            parsed.append(z)
        key = n, x, k
        bank.setdefault(key, []).append(parsed)
    return bank


def verify(directory, low=29, high=251):
    totals = Counter()
    for p in primes(low, high):
        stats = Counter(primes=1, sizes=len(list(sizes(p))))
        bank = read_bank(directory / f"P{p:03}.lean", p, stats)
        for d in groups(p):
            points = list(survivors(d, stats))
            if not points:
                continue
            stats["groups"] += 1
            key = d.n, d.x, d.k
            blocks = bank[key].pop(0)
            if not bank[key]:
                del bank[key]
            for point in points:
                require(sum(z.covers(*point) for z in blocks) == 1, (d, point))
            for z in blocks:
                require(any(z.covers(*point) for point in points), z)
        require(not bank, (p, "Unused certificate group"))
        totals.update(stats)
        print(
            f"p={p:3}  sizes={stats['sizes']:4}  points={stats['points']:4}  certificates={stats['windows']:3}",
            flush=True,
        )
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path("Ouyang/Tables"))
    parser.add_argument("--low", type=int, default=29)
    parser.add_argument("--high", type=int, default=251)
    options = parser.parse_args()
    print(dict(verify(options.directory, options.low, options.high)))
