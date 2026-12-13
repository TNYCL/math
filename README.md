# math

Formal proofs and counterexamples in Lean 4. Each project includes the mathematical statement, the proof, and instructions for checking it locally.

## Ouyang’s Conjecture 1.13 · Restricted sumsets

[Lean statement](ouyang-1-13/Ouyang/Exact.lean#L40) · [Verification logs](ouyang-1-13/paper/logs) · [Türkçe açıklama](ouyang-1-13/README.md) · [Short report (TR)](ouyang-1-13/paper/Ouyang-1.13-sonuc-raporu.pdf) · [Technical note (TR)](ouyang-1-13/paper/Ouyang-1.13-teknik-not.pdf)

Write the addition table of two nonempty sets $A,B$ modulo a prime $p$. For every row $b$ in $B$, cross out one column $f(b)$ in $A$. Several rows may choose the same column. How many distinct sums must remain?

Let $m=|A|$ and $n=|B|$. For $1\le n\le m$ and $m+2n\le p$, the formal proof establishes the bound in [Minghui Ouyang’s Conjecture 1.13, page 4](https://arxiv.org/pdf/2503.09121v3#page=4).

$$
S=\{a+b\pmod p\mid a\in A,\ b\in B,\ a\ne f(b)\},
\qquad |S|\ge m+n-3.
$$

For example, take $p=13$, $A=\{0,1,2,3,4\}$ and $B=\{0,1,2,3\}$. Cross out column 0 in the first row and column 4 in the other rows. The 16 surviving cells contain exactly six values, 1 through 6. This attains the bound. To change the choices yourself, download the [interactive table (TR)](ouyang-1-13/paper/Ouyang-1.13-tablo.html) and open it locally.

| Result | Scope | Source |
| --- | --- | --- |
| Exact minimum | At fixed admissible sizes, the minimum is $m+n-3$ for $n\ge2$ and $m-1$ for $n=1$. | [`exact_minimum`](ouyang-1-13/Ouyang/Exact.lean#L69) |
| Empty sets | If empty sets are allowed, the bound fails exactly when $B$ is empty and $m\ge4$. | [`ouyang_explicit_iff`](ouyang-1-13/Ouyang/Exact.lean#L29) |
| Optimal coefficient | For nonempty sets with $n\le m$, the hypothesis $m+cn\le p$ suffices universally exactly when $c\ge2$. | [`coefficient_iff`](ouyang-1-13/Ouyang/Coefficient.lean#L161) |

The coefficient result uses [Lev’s construction as presented by Ouyang on page 10](https://arxiv.org/pdf/2503.09121v3#page=10). The [example modulo 17](ouyang-1-13/Ouyang/Coefficient.lean#L182) violates the bound under the weaker hypothesis $m+n<p$. It lies outside the original size condition.

### How the proof works

A counterexample would leave at least $p+4-m-n$ sums missing. Each row can hit at most one of those values before deletion. [The reduction](ouyang-1-13/Ouyang/Reduction.lean) uses this observation to convert the problem into bounds on intersections of translated sets. [Further inequalities](ouyang-1-13/Ouyang/Byte.lean) force $p\le251$. Lean checks the [integer certificates](ouyang-1-13/Ouyang/Tables) for the remaining cases and [proves that the cases cover every possibility](ouyang-1-13/Ouyang/Conclusion.lean).

### Verify locally

Use Git, [Elan](https://lean-lang.org/install/), Python 3.10 or later, and a POSIX shell. The first build downloads the pinned Lean and Mathlib dependencies.

```sh
git clone https://github.com/TNYCL/math.git
cd math/ouyang-1-13
./verify.sh
```

For a Lean-only build, run `lake build` inside `ouyang-1-13`. The following checks can also be run separately.

| Command | Check |
| --- | --- |
| `./verify.sh --replay` | Recheck the local declarations in the Lean kernel. |
| `./verification/external.sh --kernel` | Export 12 main results with their dependencies and check them in an empty Lean kernel. |
| `./verification/external.sh --nanoda` | Check the exported proofs using Nanoda, an independent type checker written in Rust. |

The [statements and axiom report](ouyang-1-13/paper/logs/statements.txt) list only `propext`, `Classical.choice` and `Quot.sound` for the 12 results. The [kernel log](ouyang-1-13/paper/logs/kernel.txt) and [Nanoda log](ouyang-1-13/paper/logs/nanoda.txt) record the local checks. The [search experiments](ouyang-1-13/search/README.md) are optional.

### Review status

This work was developed with OpenAI Codex. The formal statements have passed the checks above. The mathematical interpretation and exposition are open for review. The work has not undergone independent peer review and makes no claim of priority.

## License

[Apache License 2.0](LICENSE)
