# Independent theorem statements

Tuna Yucel - [tunayucel.com](https://tunayucel.com)

The [questions for Family 001](Ouyang.lean) express the public claims using only standard Lean and Mathlib definitions. Compare them directly with the [paper](../../preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf) and [theorem map](../docs/001.md).

| Question | Solution |
| --- | --- |
| Lower bound for nonempty sets | [`Ouyang.ouyang_explicit`](../Ouyang/Exact.lean#L40) |
| Exact classification including empty sets | [`Ouyang.ouyang_explicit_iff`](../Ouyang/Exact.lean#L29) |
| Least attainable cardinality for fixed sizes | [`Ouyang.exact_minimum`](../Ouyang/Exact.lean#L69) |
| Optimal real coefficient in the size condition | [`Ouyang.coefficient_iff`](../Ouyang/Coefficient.lean#L167) |

The four `sorry` placeholders are intentional in the question module. They specify proof obligations. The solution library `Ouyang` contains zero placeholders and never imports the questions. The two libraries use the same theorem names in separate environments. Do not import both into one module.

## Reproduce the comparison

Use the pinned Lean 4.36.0 toolchain. For an isolated check, use Linux with `bubblewrap` (`bwrap`) available and enabled. From `lean/`, run

```sh
lake comparator --config ComparatorChallenges/Ouyang.json
```

The [configuration](Ouyang.json) specifies the challenge module, the solution module, all four names and the three permitted axioms. The comparator checks that the statement types agree, that the solution respects the axiom list, and that the kernel accepts the solution. Run `lake help comparator` for the installed version's requirements.

To inspect just the questions, `lake build ComparatorChallenges.Ouyang` compiles the statements and emits four expected warnings. A successful build of this target alone supplies no proof.

## What the local check establishes

The collection edition was checked on macOS using separately generated exports of the questions and solution, with the names in the configuration and the Lean toolchain's built-in targets. The Linux sandbox was unavailable. The [local comparator log](../verification/logs/comparator.txt) retains the warning. This is a diagnostic on those particular exports. It cannot attest that an untrusted checkout produced them, or replace an isolated rerun.

As a negative control, the question export was supplied as both question and answer. The comparator [rejected the incomplete answer](../verification/logs/rejection.txt) because it depended on `sorryAx`. The [export hashes](../verification/logs/comparator-exports.txt) identify the two inputs used for the local comparison.

The [solution replay and separate twelve-result export](../verification/logs/README.md) are additional checks. A match between formal statements still requires readers to compare them with the mathematical claim and its quantifiers.
