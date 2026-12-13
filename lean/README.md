# Lean formalizations

Tuna Yucel - [tunayucel.com](https://tunayucel.com)

This directory contains the Lean proofs accompanying the [mathematics and physics collection](../README.md). Each entry has a guide to the mathematical statement, a solution library, and a record of the checks performed.

| Family | Manuscript | Proof guide | Solution |
| --- | --- | --- | --- |
| 001 | [Function-restricted sumsets in prime fields](../preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf) | [Statement and theorem map](docs/001.md) | [Ouyang](Ouyang.lean) |

The [formalization catalog](formalization.yaml) follows the [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json). The [verification records](verification/logs/README.md) distinguish local checks, external proof checkers, and review of the mathematics.

## Build the solution

Start with Git, [Elan](https://lean-lang.org/install/), and Python 3.10 or later. The shell scripts use a POSIX shell on Linux or macOS. The first build downloads the toolchain and dependencies. From the root of a checkout, run

```sh
cd lean
lake build
```

All further commands on this page run from `lean/`. The [toolchain](lean-toolchain) pins Lean 4.36.0 and the [manifest](lake-manifest.json) pins nine packages, including [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Keep these revisions when reproducing an edition. If a portable installation is present at `work/tools/lean`, the scripts can use it. It is excluded from the repository.

The default build checks [Ouyang.lean](Ouyang.lean) and its imports. The proofs use ordinary kernel-checked terms, including the finite reduction, arithmetic, and coverage. The proof library has no admitted proofs. Solver output, the Rust programs, Python and experimental datasets are outside the proof dependencies. The separate [comparator questions](ComparatorChallenges/README.md) contain four deliberate placeholders and are excluded from the solution build.

## Verify the results

```sh
./verify.sh
```

This builds the library, checks twelve final statements against the permitted axioms, runs the modular table, polynomial and worked certificate checks, and re-evaluates the full integer certificate bank in Python. The Python verifier uses only the standard library. A failure exits with a nonzero status.

```sh
./verify.sh --replay
```

The second command adds [kernel replay](verification/Replay.lean) of the local solution modules in dependency order. It rejects local axioms, incomplete proofs, skipped theorems and missing targets. Compiler-generated helpers outside the kernel are listed separately in the [replay record](verification/logs/replay.txt).

For a focused check after building, run any of the following commands.

```sh
lake env lean verification/Statement.lean
lake env lean verification/Audit.lean
lake env lean verification/Illustration.lean
lake env lean verification/Arithmetic.lean
lake env lean verification/Worked.lean
python3 verification/check_tables.py
python3 verification/illustration_counts.py
```

[Statement.lean](verification/Statement.lean) prints the definitions and checks all twelve final results. [Audit.lean](verification/Audit.lean) reports the axioms used by 201 selected results. The permitted set is `propext`, `Classical.choice` and `Quot.sound`. The [theorem map](docs/001.md) explains what each test establishes.

## Check an export with its dependencies

Each command builds the solution, exports the twelve main results and their transitive dependencies to a temporary file of about 230 MiB, and checks its inventory. The file is removed when the command exits.

```sh
./verification/external.sh --inspect
./verification/external.sh --kernel
./verification/external.sh --nanoda
```

| Mode | Scope |
| --- | --- |
| `--inspect` | Reads names, proof presence and axioms. This inventory alone cannot validate proof terms. |
| `--kernel` | Runs `leanchecker --from-export` starting from an empty Lean kernel. |
| `--nanoda` | Runs the Rust checker Nanoda with [a configuration](verification/nanoda.json) that rejects extra axioms and missing targets. |

The [Lean validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains the distinction between checking proof terms and checking the intended statement. For a separate comparison of four statements, see the [comparator instructions](ComparatorChallenges/README.md).

## Reproduce the finite data

The checked data are the Lean modules in [Ouyang/Tables](Ouyang/Tables/) and [Ouyang/Scans](Ouyang/Scans/). The standard verification command reads those modules directly. It needs no optimization software.

To repeat the optional coefficient search, use a fresh output path. The search was tested with Python 3.13.2 and the [listed NumPy and SciPy versions](verification/requirements-search.txt). The generator refuses to overwrite an existing JSON Lines file.

```sh
python3 -m venv work/research
work/research/bin/python -m pip install -r verification/requirements-search.txt
work/research/bin/python verification/discover.py work/new.jsonl
python3 verification/emit_tables.py work/new.jsonl --output work/regenerated
python3 verification/check_tables.py --directory work/regenerated
diff -qr Ouyang/Tables work/regenerated
```

Different solver versions may propose different valid multipliers. A byte difference requires checking the new certificates and rebuilding the affected Lean modules before using them. To regenerate the coverage intervals in a separate directory, run

```sh
mkdir -p work/scans
(cd work/scans && python3 ../../verification/emit_scans.py)
diff -qr Ouyang/Scans work/scans/Ouyang/Scans
```

The [exploratory searches](search/README.md) and their [experimental logs](certificates/) predate the formal proof. The optional checks in that guide concern the coverage of the experiments.

## Check the files

```sh
shasum -a 256 -c SHA256SUMS
```

The [manifest of file digests](SHA256SUMS) covers the tracked files under `lean/` except the manifest itself. Compare it with the version at the commit you intend to verify. For release changes, see [history.md](../history.md).
