"""Düşük bellekle denetlenebilen kapalı satır aralıkları üretir."""

from math import isqrt
from pathlib import Path


def primes():
    return [p for p in range(29, 252) if all(p % d for d in range(2, isqrt(p) + 1))]


def pieces(prime):
    # Üst uçta daha fazla kesişim aralığı var. Son satırları tek tek denetle.
    last = prime // 3
    start = 9
    while start <= last:
        count = 1 if start + 8 >= last else 4
        end = min(last, start + count - 1)
        yield start, end
        start = end + 1


def render(p, source):
    proofs = []
    names = []
    for start, end in pieces(p):
        name = f"rows{p}_{start}"
        names.append(name)
        proofs.append(
            f"private theorem {name} : throughout {start} {end} (scanRow bank{p} {p}) = true := by\n"
            f"  decide +kernel\n"
        )
    chain = "".join(f"adjacent {name} <|\n    " for name in names[:-1]) + names[-1]
    header = f"""module

public import {source}
public import Ouyang.Tables.P{p:03}

/-!
{p} asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

"""
    return (
        header
        + "\n".join(proofs)
        + f"""
public theorem eliminated{p} : Eliminated {p} :=
  clear_prime verified{p} <|
    {chain}

end Ouyang.Scans
"""
    )


def main():
    directory = Path("Ouyang/Scans")
    directory.mkdir(exist_ok=True, parents=True)
    source = "Ouyang.Slices"
    for prime in primes():
        target = directory / f"P{prime:03}.lean"
        target.write_text(render(prime, source), encoding="utf-8")
        source = f"Ouyang.Scans.P{prime:03}"


if __name__ == "__main__":
    main()
