"""Enumerate possible sizes and peak values using integer arithmetic."""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import isqrt

BANDS = (
    (2, 3),
    (4, 4),
    (5, 5),
    (6, 6),
    (7, 8),
    (9, 10),
    (11, 14),
    (15, 18),
    (19, 23),
    (24, 29),
    (30, 99),
)


@dataclass(frozen=True, order=True)
class Dimensions:
    p: int
    n: int
    x: int
    left: int
    right: int
    k: int

    @property
    def y(self):
        return self.p + 4 - self.x - self.n

    @property
    def q(self):
        return 3 if self.k == 2 else 1


@dataclass(frozen=True)
class Block:
    p: int
    n: int
    x: int
    k: int
    sl: int
    sh: int
    bl: int
    bh: int
    cl: int
    ch: int

    @property
    def y(self):
        return self.p + 4 - self.x - self.n

    @property
    def q(self):
        return 3 if self.k == 2 else 1

    @property
    def fixed(self):
        return self.sl == self.sh and self.bl == self.bh and self.cl == self.ch

    def covers(self, s, b, c):
        return (
            self.sl <= s <= self.sh
            and self.bl <= b <= self.bh
            and self.cl <= c <= self.ch
        )


def ceil_div(a, b):
    if b <= 0:
        raise ValueError("The denominator must be positive.")
    return -(-a // b)


def primes(low=29, high=251):
    return [
        p
        for p in range(max(29, low), min(251, high) + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def sizes(p):
    for n in range(9, p // 3 + 1):
        for x in range(n, min(96, (n - 2) ** 2, 3 * n - 8, (p + 4 - n) // 2) + 1):
            y = p + 4 - x - n
            if y >= n + 4 and (p < 81 or x * (x - 1) >= 2 * (p - n - 4)):
                yield n, x


def allowed(p, n, left, k):
    if left < k + 1:
        return False
    if left >= 2 * k or k <= 4:
        return True
    t = k - 2
    if left == k + 1 and (k + 1) * (k + 2) >= 2 * (p - n):
        return False
    return all(
        (2 * m + t - 2) ** 2 < 2 * (m - 2) * (p - n)
        for m in range(max(4, left - t), t + 4)
    )


@lru_cache(None)
def gain(p, n, left):
    k = 2
    while allowed(p, n, left, k + 1):
        k += 1
    return k


def groups(p):
    for n, x in sizes(p):
        for left, right in BANDS:
            if left >= n:
                break
            yield Dimensions(p, n, x, left, right, gain(p, n, left))


def price(d, s, b, c):
    x = d.x
    return (
        d.k * max(0, b - 1 - s) * (x - s + c - b)
        + x
        + (4 + x - d.n) * c
        + (d.y - x) * (x - c)
    )


def lower_peaks(d, s):
    p, n, x, y, k, q = d.p, d.n, d.x, d.y, d.k, d.q
    rest = x * y - n - (k + 2) * (s + 1)
    b = max(2, ceil_div(rest - q * x, p - n - k - 2 - q))
    c = max(b, ceil_div(rest, p - n - k - 2))
    return b, c


def upper_second(d, s):
    x, n, k = d.x, d.n, d.k
    return min(x, ((n - 1) * x + k * (1 + s) * (x - s)) // (k * (x - s) + 4 + x - n))


def impossible_price(d, s):
    b, c = lower_peaks(d, s)
    return c > d.x or min(price(d, s, b, t) for t in (c, d.x)) > d.n * d.x


def union_possible(d, first, second, u, c):
    x, y = sorted((first + u, second))
    m = d.n - d.right
    v = d.right + d.left
    z = 4 + u - d.right
    low = max(c, ceil_div(x * y - 2 * m - v * (u + 1), d.p - m - v))

    def cost(t):
        return (
            x * 2
            + z * (x + 2) * t
            + 2 * (y - x) * (x - t)
            - 5 * x * t
            - 2 * m * (x + t)
        )

    return low <= x and min(cost(low), cost(x)) <= 0


def shift_limit(d, c):
    def largest(x, y):
        for u in range(d.right + 6, d.right, -1):
            if union_possible(d, x, y, u, c):
                return u
        return d.right

    return min(largest(d.x, d.y), largest(d.y, d.x))


def impossible_cube(d, s):
    p, x, y = d.p, d.x, d.y
    w = p * upper_second(d, s) - x * y
    h = p * x - x * y
    low = p - x * y
    if d.k < 3 or w < 0 or low > 0:
        return False

    def term(a):
        u = a * (p - a)
        pivot = -((u - p * s + w + 1) // 2)
        return (u - p * s) * pivot**2 + s * (u - pivot) ** 2

    return (
        p * (term(x) + term(y)) + 2 * d.q * (h - w) * h * h
        < 2 * d.n * (w - low) * low * low
    )


def survivors(d, stats=None):
    if stats is None:
        stats = Counter()
    p, n, x, y, k, q = d.p, d.n, d.x, d.y, d.k, d.q
    limit = min(x // 2, d.right + 6)
    stats["bands"] += 1
    if impossible_price(d, limit):
        return
    stats["after_price"] += 1
    if d.right <= 10 and d.right < n:
        limit = min(limit, shift_limit(d, 0))
    for s in range(limit, 0, -1):
        if impossible_price(d, s):
            break
        stats["losses"] += 1
        if impossible_cube(d, s):
            continue
        stats["after_cube"] += 1
        low_b, low_c = lower_peaks(d, s)
        high_b = upper_second(d, s)
        for c in range(low_c, min(x, x + y - s - low_b) + 1):
            if d.right <= 4 and s > shift_limit(d, c):
                continue
            start = max(
                low_b,
                ceil_div(x * y - n - (k + 2) * (s + 1) - q * c, p - n - k - 2 - q),
            )
            for b in range(start, min(c, high_b, x + y - s - c) + 1):
                stats["peak_pairs"] += 1
                if price(d, s, b, c) <= n * x:
                    stats["points"] += 1
                    yield s, b, c
