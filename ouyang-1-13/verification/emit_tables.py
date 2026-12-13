"""Tamsayı sertifikalarından Lean tablolarını üretir. Tüm belgeleri Lean sınar."""

import argparse
import json
from collections import defaultdict
from pathlib import Path


def literal(parts):
    return "⟨" + ",".join(map(str, parts)) + "⟩"


def rule_text(z, key, weight):
    tag, *args = key
    if tag == "min":
        rule = ".next" if args[0] == z[7] else ".first" if args[0] == 1 else ".low"
    elif tag == "max":
        rule = ".top" if args[0] == z[6] - 1 else ".peak"
    elif tag in ("cd", "ss"):
        side = "true" if args[0] == 1 else "false"
        operation = ".move" if tag == "cd" else ".slope"
        rule = " ".join(map(str, [operation, side, *args[1:]]))
    elif tag in ("v", "t"):
        operation = ".square" if tag == "v" else ".cube"
        rule = f"{operation} ({args[0]}) ({args[1]})"
    else:
        raise ValueError(tag)
    return literal([weight, rule])


def certificate(z, data):
    avg, extra, lows, rows = data
    lines = ",\n      ".join(rule_text(z, key, w) for key, w in rows)
    return literal([*avg, extra, *lows, "[" + lines + "]"])


def render(prime, groups, source):
    bank, proofs, checks = [], [], []
    for index, (dimensions, windows) in enumerate(sorted(groups)):
        p, n, x, _, _, k = dimensions
        params = literal([p, n, x, p + 4 - n - x, 3 if k == 2 else 1, k])
        boxes = ",".join(literal(z[4:]) for z, _ in windows)
        bundle = literal([params, "[" + boxes + "]"])
        bank.append(bundle)
        certs = ",\n    ".join(certificate(z, data) for z, data in windows)
        name = f"check{prime}_{index}"
        proofs.append(f"""private theorem {name} : Bundle.Safe {bundle} :=
  Bundle.verify _
    [{certs}] (by decide +kernel)
""")
        checks.append("Registry.cons " + name + " <|")
    head = f"""module

public import {source}

/-!
{prime} asalına ait tamsayı belgeleri. verification/emit_tables.py ile üretildi.
Her pencere için tüm eşitsizlikler Lean çekirdeğinde denetlenir.
-/
namespace Ouyang.Tables

set_option maxHeartbeats 0
set_option maxRecDepth 32768

"""
    table = ",\n   ".join(bank)
    steps = "\n  ".join(checks)
    return (
        head
        + "\n".join(proofs)
        + f"""
@[expose] public def bank{prime} : List Bundle :=
  [{table}]

public theorem verified{prime} : Registry bank{prime} :=
  {steps}
  Registry.nil

end Ouyang.Tables
"""
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="+")
    parser.add_argument("--output", type=Path, default=Path("Ouyang/Tables"))
    args = parser.parse_args()
    groups = defaultdict(list)
    for path in args.path:
        with path.open(encoding="utf-8") as handle:
            for line in handle:
                d, zs = json.loads(line)
                groups[d[0]].append((d, zs))
    args.output.mkdir(parents=True, exist_ok=True)
    source = "Ouyang.Registry"
    for p, data in sorted(groups.items()):
        (args.output / f"P{p:03}.lean").write_text(
            render(p, data, source), encoding="utf-8"
        )
        source = f"Ouyang.Tables.P{p:03}"


if __name__ == "__main__":
    main()
