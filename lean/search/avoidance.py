"""Search addition tables for Ouyang's Conjecture 1.13."""

import argparse
import json
import math
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, math.isqrt(p) + 1))


def build_problem(p, m, n, symmetry=True):
    size = p - m - n + 4
    assert is_prime(p) and 3 <= n <= m and m + 2 * n <= p
    variables = IDPool()
    problem = CNF()
    columns, rows, absent = [
        [variables.id((tag, i)) for i in range(p)] for tag in ("A", "B", "T")
    ]

    def minimum(literals, count):
        problem.extend(
            CardEnc.atleast(
                lits=literals, bound=count, vpool=variables, encoding=EncType.seqcounter
            ).clauses
        )

    # Fazla elemanlar koşulları bozmadan sonradan atılabilir.
    minimum(columns, m)
    minimum(rows, n)
    minimum(absent, size)
    for b in range(p):
        hits = []
        for a in range(p):
            hit = variables.id(("hit", b, a))
            hits.append(hit)
            problem.append([-columns[a], -rows[b], -absent[(a + b) % p], hit])
            problem.append([-hit, columns[a]])
            problem.append([-hit, rows[b]])
            problem.append([-hit, absent[(a + b) % p]])
        problem.extend(
            CardEnc.atmost(
                lits=hits, bound=1, vpool=variables, encoding=EncType.seqcounter
            ).clauses
        )
        if symmetry and b in (0, 1):
            problem.append(hits)

    if symmetry:
        # Cauchy–Davenport ile en az üç satır T'ye değer verir. Bunlardan ikisini
        # 0 ve 1'e taşıyıp ilk satırdaki tek kesişimi 0'a öteleyebiliriz.
        for lit in (columns[0], rows[0], rows[1], absent[0]):
            problem.append([lit])
        # Tüm A ve T elemanlarının 0 dışındaki kesişimi boş olmalıdır.
        for i in range(1, p):
            problem.append([-columns[i], -absent[i]])

    return problem, (columns, rows, absent)


def solution(p, m, n, groups, assignment):
    selected = {i for i in assignment if i > 0}
    columns, rows, absent = (
        [i for i, lit in enumerate(group) if lit in selected] for group in groups
    )
    columns, rows = columns[:m], rows[:n]
    forbidden = []
    for b in rows:
        hits = [a for a in columns if (a + b) % p in absent]
        assert len(hits) <= 1
        forbidden.append(hits[0] if hits else columns[0])
    sums = sorted(
        {(a + b) % p for b, f in zip(rows, forbidden) for a in columns if a != f}
    )
    assert len(sums) + 3 < len(columns) + len(rows)
    return {"p": p, "A": columns, "B": rows, "f": forbidden, "S": sums}


def run_case(p, m, n, name, limit, symmetry):
    start = time.monotonic()
    problem, groups = build_problem(p, m, n, symmetry)
    result = {"p": p, "m": m, "n": n, "solver": name, "symmetry": symmetry}
    with Solver(name=name, bootstrap_with=problem.clauses) as solver:
        if limit:
            solver.conf_budget(limit)
            answer = solver.solve_limited()
        else:
            answer = solver.solve()
        result["status"] = {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[answer]
        if answer:
            result["certificate"] = solution(p, m, n, groups, solver.get_model())
        result["conflicts"] = solver.accum_stats()["conflicts"]
    result["seconds"] = round(time.monotonic() - start, 4)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--min-prime", type=int, default=11)
    parser.add_argument("--max-prime", type=int, default=31)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--no-symmetry", action="store_true")
    parser.add_argument("--interior", action="store_true")
    parser.add_argument("--rows", type=int, default=0)
    parser.add_argument("--directory", type=Path, default=Path("certificates"))
    args = parser.parse_args()
    for p in range(args.min_prime, args.max_prime + 1):
        if not is_prime(p):
            continue
        for n in range(p // 3, 2, -1):
            if args.rows and args.rows != n:
                continue
            for m in range(p - 2 * n, n - 1 if args.interior else p - 2 * n - 1, -1):
                status = run_case(
                    p, m, n, args.solver, args.limit, not args.no_symmetry
                )
                print(json.dumps(status), flush=True)
                if "certificate" in status:
                    args.directory.mkdir(exist_ok=True, parents=True)
                    target = args.directory / f"witness-{p}-{m}-{n}.json"
                    target.write_text(
                        json.dumps(status["certificate"], indent=2) + "\n"
                    )
                    return


if __name__ == "__main__":
    main()
