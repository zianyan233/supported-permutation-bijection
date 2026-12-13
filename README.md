# A bijective proof for marked permutation factorizations

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](lean/Answer.lean#L149) · [Statement audit](AUDIT.md) · [Executable bijection](verification/swap.py) · [Verification record](verification/RESULTS.md)

## Problem source

Steven N. Karp and Kevin Purbhoo, [Universal Plücker coordinates for the Wronski map and positivity in real Schubert calculus](https://doi.org/10.1090/jams/1087), *Journal of the American Mathematical Society*, [in press](https://mathjournals.org/cgi-bin/mstrack/accepted_papers/jams). Numbering here refers to [Problem 5.24 in arXiv:2309.04645v2, p. 67](https://arxiv.org/pdf/2309.04645v2#page=67), not to a journal page. The journal reference identifies the source of the problem, not a publication of this preprint.

## Result

Karp and Purbhoo prove an equality of cardinalities in Theorem 5.23, equation (5.16). They ask for a **bijective proof**. This preprint gives one: for every $\theta\in S_n$, $Z\subseteq[n]$ and pair of partitions $\lambda,\mu$, it constructs

$$
\operatorname{Fac}_{\theta,Z}(\lambda,\mu)
\longleftrightarrow
\operatorname{Fac}_{\theta,Z}(\mu,\lambda).
$$

A pair $(\sigma_X,\pi_Y)$ has product $\sigma\pi=\theta$ (right factor first), union $X\cup Y=[n]$ and intersection $X\cap Y=Z$. Fixed points in each declared support count as one-cycles. Both cycle partitions change places while the product and these two sets stay fixed. The individual supports may change.

For example, $(12)$ on $\{1,2,3\}$ followed in the written pair by $(234)$ on $\{2,3,4\}$ maps to $(123)$ on $\{1,2,3\}$ and $(34)$ on $\{2,3,4\}$. Both products are $(1234)$ and both intersections are $\{2,3\}$. The ordinary Hurwitz move changes the intersection to $\{1,3\}$. [Replay this example](verification/example.py).

The construction uses local transposition switches, integer elimination on a matrix independent of the factorization sets, and a matching restricted to edges supplied by a bijection of labelled copies. It does not assume (5.16) or pair inputs by rank in two equally sized lists. This is an algebra-assisted construction. It may explore an entire fiber; it is not a claim of locality or efficiency.

## What is checked

- The Lean theorem `SupportedSwap.Mark.problem524` proves existence of the equivalence for the full original statement, including $n=0$. [The audit](AUDIT.md) identifies the declared one-cycle convention and explains the dependency chain. The paper also allows arbitrary prescribed unions; the final Lean statement is for full union.
- [The reference map](verification/swap.py) implements `swap` and `unswap` with deterministic matching choices. Use zero-based image tuples and bit masks for the supports. The code and the paper's running-time estimate are not extracted from or verified by Lean.
- Exact checks cover every supported pair through five letters. [A separate checker](review.py) tests decorated switches and signed coefficients, and recomputes inverse images after clearing the matching and copy caches. The tests supplement the general proof.

## Reproduce

From the repository root with Bash, Elan, Lake and Python 3.10+ (standard library only, no optimization flags):

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get)
bash verification/replay.sh
bash verification/test.sh
python3 verification/example.py | diff -u verification/example.log -
```

The first setup may download dependencies. The [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin Lean 4.33.1 and Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`. The replay compiles the 16 project modules in order in a fresh temporary directory, treats warnings as errors and compares [69 dependency reports](verification/axioms.txt). Only if the identical pinned dependencies are already on `LEAN_PATH`, use `bash verification/replay.sh --local` instead. The local pinned mode was used for the included verification record. Python checks can be run separately with the last two commands. Seeded sample choices and the formatting of counters can vary across Python versions; recorded output uses CPython 3.12.16.

Rebuild the paper with two passes of `pdflatex -no-shell-escape -halt-on-error main.tex` in [paper/](paper/). Check the distributed hashes before rebuilding: PDF metadata can vary. [File inventory](MANIFEST.json) · [Checksums](SHA256SUMS)

## Disclosure

AI assistance was used in developing the argument, writing the manuscript and formalization, and checking the construction. Separate computational checks are not external peer review.

[MIT license](LICENSE) · [Citation metadata](CITATION.cff)
