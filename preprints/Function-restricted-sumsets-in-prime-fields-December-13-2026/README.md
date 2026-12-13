# [Function-restricted sumsets in prime fields](paper.pdf)

**Tuna Yucel - [tunayucel.com](https://tunayucel.com)**

December 13, 2026 · Additive combinatorics · [Family 001](../../CONTENTS.md#family-001)

This paper proves the nonempty-set case of [Ouyang’s Conjecture 1.13](https://arxiv.org/pdf/2503.09121v3#page=4), computes the exact minimum for each admissible pair of sizes, and identifies the optimal coefficient in the linear size condition. The counterexamples for smaller coefficients use Lev’s construction.

[Formal statements](../../lean/docs/001.md) · [Verify the proof](../../lean/README.md) · [Worked examples](../../reasoning_traces/function-restricted-sumsets.pdf) · [Interactive table](table.html)

Download `table.html` and open it locally to try different deletion patterns. It contains all scripts and styles needed for the examples.

## Citation

```bibtex
@misc{yucel2026functionrestricted,
  author       = {Yucel, Tuna},
  title        = {Function-restricted sumsets in prime fields},
  year         = {2026},
  month        = dec,
  howpublished = {Research preprint, December 13, 2026},
  url          = {https://github.com/TNYCL/math/blob/main/preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf}
}
```

## Build the paper

Run these commands from this directory with [Tectonic](https://tectonic-typesetting.github.io/) installed. The first build may download TeX packages.

```sh
cd build
tectonic --outdir .. main.tex
mv ../main.pdf ../paper.pdf
```

The [source](build/main.tex) includes the section files and [bibliography](build/references.tex). The LaTeX build and the Lean verification are independent.

## Version and review

This is the English collection edition of the [initial release](https://github.com/TNYCL/math/tree/1c270b07b5243075b72d639fab1cc0234b317153/ouyang-1-13). The research and exposition were developed with OpenAI Codex. The formal verification covers the statements identified in the [theorem map](../../lean/docs/001.md). Independent scholarly review is pending. No claim of priority is made.
