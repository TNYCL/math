# Mathematics and Physics

Tuna Yucel - [tunayucel.com](https://tunayucel.com) · [tnycl.com](https://tnycl.com)

This repository collects research manuscripts, formal proofs, and reproducible experiments in mathematics and physics. Each entry starts with a question and records the result, its assumptions, and the evidence behind it.

## Navigating the collection

- Read the [research catalog](overview.pdf) for a brief account of each result, grouped by subject. The [LaTeX source](overview.tex) is available alongside it.
- Browse the [manuscript map](CONTENTS.md) for abstracts, papers, and supporting material.
- The [preprints](preprints/) include a PDF, LaTeX sources, build instructions, and a BibTeX citation for each manuscript.
- The [Lean library](lean/README.md) contains the formal proofs. The [formalization catalog](lean/formalization.yaml) maps results to their Lean declarations. The [comparator instructions](lean/ComparatorChallenges/README.md) explain how to check the statements separately.
- The [proof guides](reasoning_traces/) explain selected arguments through worked examples.
- The [release history](history.md) records revisions and links to earlier versions.

## Evidence and review

Each manuscript states what has been proved, what has been tested, and what remains unresolved. A formal check applies to the exact mathematical statement encoded in the proof. For physical models, the empirical evidence and the assumptions connecting the model to observations require separate assessment.

The collection includes work developed with OpenAI Codex. Each entry records the checks performed and its review status. Reports of errors, missing references, and related work are welcome through [issues](https://github.com/TNYCL/math/issues). Please include the manuscript version and the relevant page, theorem, or file.

## Versions and citations

Cite the dated version of a manuscript using the BibTeX entry in its directory. For a stable link to the accompanying code, select the Git commit used for your verification.

To rebuild the catalog, run `tectonic overview.tex` from the repository root. Each preprint includes its own build instructions. The PDFs and their editable sources are distributed together.

[Apache License 2.0](LICENSE)
