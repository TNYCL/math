# Mathematics and physics manuscripts

Tuna Yucel - [tunayucel.com](https://tunayucel.com)

**1 manuscript in 1 research family.** [Read the overview](overview.pdf) · [Browse the release history](history.md)

## Manuscript map

A family groups a result with its companion papers, alternative proofs, and related consequences. Its number is a stable identifier.

### Additive combinatorics

<a id="family-001"></a>

### 001. Restricted sumsets in prime fields

In a modular addition table, cross out one entry in every row. How many different sums must survive? This family determines the minimum in Ouyang’s size range and identifies the smallest possible coefficient in the size condition.

#### [Function-restricted sumsets in prime fields](preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf)

Tuna Yucel · December 13, 2026 · Research preprint

Let $A,B$ be nonempty subsets of a prime field of order $p$ with $|B|\le |A|$. An arbitrary function from $B$ to $A$ forbids one summand for each element of $B$. If $|A|+2|B|\le p$, the remaining sums occupy at least $|A|+|B|-3$ residues. The proof reduces a possible counterexample to primes at most 251 and eliminates the remaining cases using integer certificates. The paper gives equality examples, accounts for empty sets, and uses Lev’s construction to show that the coefficient 2 is optimal.

| Material | Location |
| --- | --- |
| Manuscript | [PDF](preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf) · [LaTeX](preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/build/) · [Citation and versions](preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/README.md) |
| Exposition | [Worked examples](reasoning_traces/function-restricted-sumsets.pdf) · [Interactive addition table](preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/table.html) |
| Formalization | [Scope and theorem map](lean/docs/001.md) · [Main statements](lean/Ouyang/Exact.lean) · [Coefficient theorem](lean/Ouyang/Coefficient.lean) |
| Checks | [Verification instructions](lean/README.md) · [Comparator questions](lean/ComparatorChallenges/README.md) · [Logs](lean/verification/logs/) |

The stated results have been checked in Lean. The exposition and its correspondence to the source question have not undergone independent peer review.
