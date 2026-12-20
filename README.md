# A sharp strong-damping bound for odd polynomial Liénard equations

**Kun Feng** · Beijing University of Chemical Technology · [kunfengphd@gmail.com](mailto:kunfengphd@gmail.com)

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Lean sources and build instructions](lean/) · [Kernel replay log](lean/replay.log) · [中文说明](README.zh.md)

The oscillator is

$$
\ddot x+\varepsilon P(x^2)\dot x+x=0,\qquad \deg P=n\ge 1,\quad p_n>0.
$$

The primitive of the damping has degree $2n+1$. Theorem 23.2 gives a computer-assisted proof that for each **fixed** real polynomial $P$, the sum of cycle multiplicities is at most $n$ for all sufficiently large positive $\varepsilon$. The threshold may depend on every coefficient of $P$.

In every degree, $P(z)=\prod_{i=0}^{n-1}(z-8^i)$ attains the bound with simple cycles at every positive strength. The construction uses a particular polynomial in each degree. The upper bound for arbitrary polynomials at intermediate strengths remains open already for the ninth-degree primitive.

## Reading the proof

| Location | Question |
|---|---|
| Sections 1–4 | How are cycles counted by a half-return, and when is the bound attained? |
| Sections 10–22 | How do repeated critical heights and competing scales affect the number of contacts? |
| Theorems 23.1 and 23.2 | How do the local intersection bounds enter the global count with multiplicity? |
| Sections 24–26 | How many cycles can coexist with few damping sign changes, and what does an impulse do in a single mechanical mode? |
| Verification and reproducibility | Which estimates use programs, which statements were checked in Lean, and what assumptions remain? |

The mechanical oscillator is an illustrative model. Its parameters and impulse thresholds are not measurements on a machine.

## Scope of verification

The proof combines analytic arguments, integer and rational calculations, and interval enclosures. The Lean development verifies part of this chain. In particular, the present formal statements still take analytic flow and crossing data, geometric localization, and parts of the numerical enclosures as hypotheses. **There is no end-to-end Lean proof of Theorem 23.2 from the polynomial hypotheses alone.**

The recorded kernel replay covers 89 modules, including supplementary algebraic estimates, and 1,871 local environment entries. The count includes definitions and generated declarations. The logs include 333 axiom queries. See [the formalization guide](lean/README.md) for the exact scope and toolchain.

The positive-branch subdivision contains 35,368 final boxes and 66 retried parent boxes. The 16,386,668 forward nodes count initial points and retries. The Lean checker covers terminal inequalities, mesh geometry, stop indices, and a common radius table. The [separate integer audit](checks/exact9.log) checks 4,962,810,264 executed interval operations. That audit runs outside Lean.

## Reproduction

Use a fresh checkout of tag `v1`. Run the commands from the repository root with Python 3.10 or later, with assertions enabled. Use a working copy for scripts that regenerate files.

```sh
python -B verify_files.py
python -B check.py
```

The first command verifies the release manifest. The second checks the archived replay log against the Lean sources, reconstructs the integer records, and runs selected arithmetic checks. It does not compile Lean or rerun all interval programs.

| Command | Work performed |
|---|---|
| `python -B lean/run.py` | Compile the Lean sources in an empty temporary directory and replay the declarations. Requires the [pinned dependencies](lean/README.md). |
| `python -B witness_replay.py` | Recompile the 36 terminal-certificate modules with Lean's Init alone. |
| `python -B run_certificates.py` | Compile and run fourteen small-order enclosure programs, for even orders 2 through 14. |
| `python -B run_uniform.py` | Rebuild the incoming table and rerun the two positive-branch calculations for even orders 16 through 998. |
| `python -B rerun9.py` | Reconstruct the subdivision, compare the raw terminal words and audit the interval operations using integer arithmetic. |
| `python -B radii9.py` and `python -B packrad.py` | Regenerate the public radius data and compare the 16,468 rows with the Lean table. |
| `python -B dyadic_test.py` | Test the external arithmetic checker against rational arithmetic and negative controls. |
| `python -B negative/recheck8.py` | Recompute the curvature bounds on the negative branch. |
| `python -B engineering/impact.py` | Reproduce the rational inequalities for the impulse example. |

The numerical code assumes IEEE binary64, round-to-nearest arithmetic, subnormals, and no reassociation or fused multiply-add contraction. For the full audit use a C++17 compiler with unsigned 128-bit integers and `__builtin_bit_cast`. The scripts were tested on Windows with Clang from the specified Lean distribution. On other systems set `CC` and `CXX` as needed.

To typeset the paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times. The bibliography and figure are included in the source. The archive in [arxiv/](arxiv/) is the standalone TeX submission package. The version label refers to this repository.

## Citation

Kun Feng. *A sharp strong-damping bound for odd polynomial Liénard equations*. Preprint, 2026. [Versioned source and computational supplement](https://github.com/kunfengphd/odd-lienard-strong-damping/tree/v1).
