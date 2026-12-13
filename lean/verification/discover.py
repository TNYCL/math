"""Search for integer certificates using constraints on the distributions.

SciPy proposes coefficients. Python and Lean check the resulting constraints
using exact arithmetic. Verification of the published tables is independent
of the search procedure.
"""

import argparse
import json
import warnings
from collections import defaultdict
from dataclasses import astuple
from math import gcd
from pathlib import Path

import numpy as np
from bounds import Block, groups, primes, survivors
from check_tables import decode_rules, evaluate
from emit_tables import rule_text
from scipy.optimize import OptimizeWarning, linprog


def suggest(z, slopes=False, wide=False, energy=False, more=False):
    """Return dual multipliers for a joint linear program on three distributions."""
    p, n, x, y, s, u, k, q, b, c = z.p, z.n, z.x, z.y, z.sl, z.sh, z.k, z.q, z.bl, z.cl
    size = x + min(y, p - y) + z.ch + 3 - 2 * s
    limits = [(0, z.ch + 1), (z.ch + 1, z.ch + x + 2 - s), (z.ch + x + 2 - s, size)]
    values = np.arange(size)

    def indicator(j):
        return np.where((values >= limits[j][0]) & (values < limits[j][1]), 1, 0)

    def coordinate(j):
        return (values - limits[j][0] + (s if j else 0)) * masks[j]

    def prefix(j, t):
        stop = min(limits[j][1], limits[j][0] + t + 1 - (s if j else 0))
        return masks[j] * (values < stop)

    masks = [indicator(j) for j in range(3)]
    total, left, right = masks
    locations = [coordinate(j) for j in range(3)]
    g, lx, ly = locations
    cross = [prefix(0, t) for t in range(x + 1)]
    layers = {j: [prefix(j, t) for t in range(a + 1)] for j, a in [(1, x), (2, y)]}
    deviations = [
        g * p - x * y * total,
        x * (p - x) * left - p * lx,
        y * (p - y) * right - p * ly,
    ]
    axis = [0, x * (p - x), y * (p - y)]
    coefficients = [1, p - 2 * x, p - 2 * y]
    matrix, rhs, names, equalities, targets, penalties = [], [], [], [], [], []

    def add(row, bound, name, penalty=1.0):
        matrix.append(row)
        rhs.append(bound)
        names.append(name)
        penalties.append(penalty)

    # Her dağılımın toplam kütlesi ve birinci momenti sabittir.
    for j, a in enumerate((0, x, y)):
        equalities.extend((masks[j], locations[j]))
        targets.extend((p - int(j != 0), a * (p - a) if j else x * y))

    add(-cross[1], -n, ("min", 1))
    add(-cross[min(u + 1, x)], -n - k - 2, ("min", min(u + 1, x)))
    add(-cross[z.bh], q - p, ("min", z.bh))
    add(cross[b - 1], p - q - 1, ("max", b - 1))
    add(cross[c - 1], p - 1, ("max", c - 1))

    for j, a in ((1, x), (2, y)):
        side = layers[j]
        for i in range(s, c - 1):
            inc = k if i >= u and i + 1 < b else 0
            add(side[i] - cross[i + 1], -n - inc, ("cd", j, i), 0.1)
        if slopes:
            for h in range(2 * s, a):
                if wide and h < 3 * a // 5:
                    continue
                for t in range(s, h // 2 + 1):
                    i = h - t
                    w = a * (a - 1)
                    d = min(w, (p - 1) * (a - i))
                    e = min(w, (p - 1) * (a - t) - d)
                    if e > 0:
                        divisor = gcd(w, d, e)
                        w0, d0, e0 = w // divisor, d // divisor, e // divisor
                        add(
                            d0 * side[i] + e0 * side[t] - w0 * side[h],
                            0,
                            ("ss", j, i, t, d0, e0, w0),
                            2.0,
                        )

    # İkinci ve üçüncü momentler için tamsayı doğrultuları.
    def moment(weights, basis, origin):
        return (
            -sum(w * r for w, r in zip(weights, basis)),
            sum(w * r for w, r in zip(weights, origin)),
        )

    squares = [w * w for w in deviations]
    square_constants = [w * w for w in axis]
    cubes = [p * w * w * w for w in deviations]
    cube_constants = [p * w * w * w for w in axis]
    for j in range(3):
        a = coefficients[j] ** 2 if j else coefficients[1] * coefficients[2]
        cubes[j] = cubes[j] - 3 * a * squares[j]
        cube_constants[j] -= a * square_constants[j]
    cube_constants[0] += 2 * coefficients[1] * coefficients[2] * axis[1] * axis[2]
    directions = [
        (1, 1),
        (0, 1),
        (1, 0),
        (1, 2),
        (2, 1),
        (1, 4),
        (4, 1),
        (1, -1),
        (3, 4),
        (4, 3),
        (9, 10),
        (10, 9),
        (2, 5),
        (3, 5),
        (4, 5),
        (1, 8),
    ]
    if more:
        directions.extend((i, 20) for i in range(1, 28))
    for i, j in directions:
        row, bound = moment([-2 * i * j, i * i, j * j], squares, square_constants)
        if i * j > 0:
            add(row, bound, ("v", i, j), 0.1)
        row, bound = moment([2 * i * j, i * i, j * j], cubes, cube_constants)
        add(row, bound, ("t", i, j), 0.1)

    objective = np.zeros(size + 1)
    objective[-1] = 1
    norms = np.maximum(1, np.max(np.abs(matrix), axis=1))
    inequalities = np.column_stack(
        (np.array(matrix) / norms[:, None], -np.array(penalties))
    )
    upper = np.array(rhs) / norms
    scale = np.maximum(1, np.max(np.abs(equalities), axis=1))
    equations = np.column_stack(
        (np.array(equalities) / scale[:, None], np.zeros(len(scale)))
    )
    fixed = np.array(targets) / scale
    for _ in range(40):
        # HiGHS'a doğrudan aktarılan eşzamanlılık seçeneğini kullanıyoruz.
        with warnings.catch_warnings():
            warnings.filterwarnings(
                "ignore",
                message="Unrecognized options detected.*threads.*",
                category=OptimizeWarning,
            )
            result = linprog(
                objective,
                A_ub=inequalities,
                b_ub=upper,
                A_eq=equations,
                b_eq=fixed,
                options={
                    "threads": 1,
                    "primal_feasibility_tolerance": 1e-9,
                    "dual_feasibility_tolerance": 1e-9,
                },
            )
        if not result.success:
            return None
        if result.fun > 1e-7:
            break
        if not energy:
            return None

        # Enerji eşitliğine dayalı yeni bir eşitsizlik ekle.
        solution = result.x[:-1]
        first, second = (np.array(layers[j][:-1]) for j in (1, 2))
        a1, a2 = first @ solution, second @ solution
        target = (g * g) @ solution - x * y
        if sum(np.minimum.outer(a1, a2).ravel()) + 1e-6 >= target:
            return None
        indices = np.searchsorted(a2, a1)
        counts = x - np.searchsorted(np.sort(indices), np.arange(y), side="right")
        row = g * g - (y - indices) @ first - counts @ second
        names.append(("ord",))
        norm = max(1, max(abs(row)))
        norms = np.r_[norms, norm]
        inequalities = np.vstack([inequalities, np.r_[row / norm, -0.1]])
        upper = np.r_[upper, x * y / norm]
    else:
        return None
    weights = -result.ineqlin.marginals / norms
    averages = -result.eqlin.marginals / scale
    return [(key, t) for key, t in zip(names, weights) if t > 1e-29], averages


def exact_weights(z, suggestion):
    lines, coefs = suggestion
    for digits in (17, 21, 25, 29, 35, 40, 45):
        scale = 10**digits
        averages = [round(float(coefs[i]) * scale) for i in (1, 3, 5)]
        weights = defaultdict(int)
        extra = 0
        for key, coefficient in lines:
            value = round(float(coefficient) * scale)
            if not value:
                continue
            if key[0] == "ord":
                extra += value
            else:
                weights[key] += value
        divisor = gcd(*averages, extra, *weights.values()) or 1
        avg = [a // divisor for a in averages]
        extra //= divisor
        rows = [(key, w // divisor) for key, w in weights.items()]
        encoded = ",".join(rule_text(astuple(z), key, w) for key, w in rows)
        margin, lows = evaluate(z, avg, extra, decode_rules(encoded))
        if margin > 0:
            return avg, extra, lows, rows
    return None


def split(d, points):
    s, b, c = zip(*points)
    z = Block(d.p, d.n, d.x, d.k, min(s), max(s), min(b), max(b), min(c), max(c))
    options = [{}, {"slopes": True, "wide": True}]
    if z.fixed:
        options.extend(
            [
                {"slopes": True, "energy": True},
                {"slopes": True, "energy": True, "more": True},
            ]
        )
    for settings in options:
        result = suggest(z, **settings)
        if result is not None:
            cert = exact_weights(z, result)
            if cert is not None:
                yield astuple(z), cert
                return
    if z.fixed:
        raise ArithmeticError(f"No certificate found for {z}")
    widths = [3 * (z.sh - z.sl), z.bh - z.bl, z.ch - z.cl]
    index = max(range(3), key=lambda i: widths[i])
    mid = ([z.sh, z.bh, z.ch][index] + [z.sl, z.bl, z.cl][index]) // 2
    yield from split(d, [a for a in points if a[index] <= mid])
    yield from split(d, [a for a in points if a[index] > mid])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--low", type=int, default=29)
    parser.add_argument("--high", type=int, default=251)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="utf-8") as handle:
        for p in primes(args.low, args.high):
            count = 0
            for d in groups(p):
                points = list(survivors(d))
                if points:
                    certs = list(split(d, points))
                    count += len(certs)
                    print(json.dumps((astuple(d), certs)), file=handle, flush=True)
            print(f"p={p}  certificates={count}", flush=True)


if __name__ == "__main__":
    main()
