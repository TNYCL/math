"""Read target theorem names and the axiom list from an exported proof.

This inventory does not check proof terms. For type checking, feed the
same file to Nanoda or to an empty Lean kernel.
"""

import argparse
import json
from pathlib import Path


def inspect(path, config):
    expected = set(config["pp_declars"])
    allowed = set(config["permitted_axioms"])
    names = {0: ""}
    results = set()
    axioms = set()
    count = 0
    with path.open(encoding="utf-8") as data:
        header = json.loads(next(data))["meta"]
        for line in data:
            # İfade ağaçlarını açmadan adlara ve bildirimlere bakıyoruz.
            if not line.startswith(('{"in":', '{"thm":', '{"axiom":')):
                continue
            entry = json.loads(line)
            if "in" in entry:
                item = entry.get("str") or entry["num"]
                prefix = names[item["pre"]]
                last = str(item["str"] if "str" in entry else item["i"])
                names[entry["in"]] = (prefix + "." if prefix else "") + last
            elif "axiom" in entry:
                axioms.add(names[entry["axiom"]["name"]])
            elif "thm" in entry:
                count += 1
                item = entry["thm"]
                name = names[item["name"]]
                if name in expected:
                    if "value" not in item or name in results:
                        raise ValueError(name)
                    results.add(name)
    if results != expected or axioms != allowed:
        raise ValueError((expected - results, axioms, allowed))
    print("Lean", header["lean"]["version"], "format", header["format"]["version"])
    print("Axioms", ", ".join(sorted(axioms)))
    print("Theorems including dependencies", count)
    print("Main results", len(results))
    print("\n".join(sorted(results)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    config_path = Path(__file__).with_name("nanoda.json")
    inspect(args.path, json.loads(config_path.read_text(encoding="utf-8")))
