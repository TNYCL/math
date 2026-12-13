# Exploratory counterexample searches

Tuna Yucel - [tunayucel.com](https://tunayucel.com)

These programs record experiments that preceded the proof of [Family 001](../docs/001.md). No Lean theorem reads these logs. Run the commands below from `lean/`.

## Small primes in Rust

The Rust examples require Cargo. To run the unit tests, try two small searches and check the recorded class counts, use

```sh
cargo test --manifest-path search/Cargo.toml --locked
cargo run --manifest-path search/Cargo.toml --release --locked -- 13 --interior
cargo run --manifest-path search/Cargo.toml --release --locked -- 19 --frontier
python3 verification/check_counts.py
python3 verification/check_frontier.py
```

- The default search tests equality in the size condition. The `--interior` option adds the admissible sizes away from that boundary with at least three rows. The files named `exhaustive-*.jsonl` in [certificates](../certificates/) cover 438 size triples for primes from 11 through 37. [check_counts.py](../verification/check_counts.py) checks the sizes and the counts of affine equivalence classes using Burnside's lemma.
- The `--frontier` option uses a necessary intersection condition for at least six rows. The files named `frontier-*.jsonl` cover 529 size triples for primes from 19 through 47. [check_frontier.py](../verification/check_frontier.py) computes expected counts of cyclic classes and loss bounds. The extra Rust run at 53 stopped after the full Lean argument was completed. No experimental result for 53 is claimed here. The [Lean verification for 53](../Ouyang/Scans/P053.lean) is complete.
- The two ranges overlap. Adding their counts would double-count some sizes. Agreement of class counts checks the logs and leaves the correctness of the search implementation as a separate question. The [formal proof](../Ouyang/Main.lean) is independent of both searches.

## Heuristic search

```sh
cargo run --manifest-path search/Cargo.toml --release --locked --bin explore -- 59 61 20 1000 13122026
```

The arguments are the lower and upper prime limits, the trial count, the number of steps and the random seed. This command runs a small example. The [larger experiment](../certificates/explore-large.jsonl) records 47 primes from 59 through 307. A `NO_HIT` entry means only that the trials found no violation.

## Small instances by satisfiability

The optional [Python search](avoidance.py) uses `python-sat`. Try a small instance in an isolated environment.

```sh
python3 -m venv work/sat
work/sat/bin/python -m pip install python-sat==1.9.dev27
work/sat/bin/python search/avoidance.py --max-prime 13 --interior
```

A `SAT` answer supplies a candidate witness to check against the original statement. An `UNSAT` answer excludes solutions in the encoded instance. An `UNKNOWN` answer leaves that instance unresolved within the available budget. None of these statuses enters the formal proof.
