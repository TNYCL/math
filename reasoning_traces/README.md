# Proof guides

Tuna Yucel - [tunayucel.com](https://tunayucel.com)

These guides explain selected arguments with worked examples and independent checks. Each guide points to the full derivation and its review status.

## 001. How many sums survive a row deletion?

[Read the four-page guide](function-restricted-sumsets.pdf) · [LaTeX source](function-restricted-sumsets.tex) · [Full paper](../preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf) · [Theorem map](../lean/docs/001.md)

The first table shows why four deletions can remove just two distinct values. The second tests a weaker size condition. The guide then explains the reduction to finitely many parameters and works through an integer contradiction at 31.

Download the [interactive table](../preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/table.html) and open it locally to change the deleted cells. To reproduce the three example distributions without a browser, run `python3 lean/verification/illustration_counts.py` from the repository root.

## Build

From this directory, run `tectonic function-restricted-sumsets.tex`. The first build may download TeX packages. The manuscript and the guide can be built independently.
