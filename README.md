# Daykin's logarithmic Shapiro inequality

[Research note (PDF)](output/pdf/daykin-log-shapiro.pdf) · [中文说明](README.zh-CN.md) · [Lean theorem](LogShapiro.lean) · [Prior work](PRIOR_ART.md) · [Verification log](verification.txt)

[Daykin's conjecture (10)](https://doi.org/10.1017/S0013091500026985) asks whether the logarithmic sum of the normalized Shapiro ratios is nonnegative. We give a proof for every cycle length. It also bounds the variation between consecutive entries. A separate power estimate narrows the range of the universal exponent discussed by [Diananda](https://sgmathsociety.org/smsmedley/Vol-05-3/Inequalities%20for%20some%20cyclic%20sums%28PH%20Diananda%29.pdf#page=3).

## Results

Let $n\ge1$. Take a periodic sequence of nonnegative reals with period $n$ and $x_i+x_{i+1}>0$. All sums run over one period. Define

$$
r_i=\frac{2x_i}{x_{i+1}+x_{i+2}},\qquad
E=\sum_i\left(\frac{x_i-x_{i+1}}{x_i+x_{i+1}}\right)^2,\qquad
S_p=\sum_i r_i^p.
$$

Use natural logarithms and $0\log 0=0$. The main estimates are

$$
\sum_i r_i\log r_i\ge \frac E3,\qquad
S_p\ge n+\frac{pE}{360}\quad\text{for every real }p\ge\frac{13}{12}.
$$

Equality at the original targets $0$ and $n$, respectively, holds precisely on positive constant sequences. The proof covers isolated zeros. For example, on $(1,0,1,0)$ the four ratios are $2,0,2,0$. Here $E=4$, and the logarithmic sum is $4\log 2\ge 4/3$.

For $p\ge1$ the bound $S_p\ge n$ holds on **every** admissible cycle exactly when $p\ge p_*$. The endpoint belongs to this set and satisfies

$$
\frac{\log(3/2)+1/3}{\log 2}\le p_*\le\frac{13}{12}.
$$

The endpoints are approximately 1.065861 and 1.083333. [Godunova and Levin, Theorem 3 (1973)](https://doi.org/10.1007/BF01147447) give a sufficient exponent of about 1.269498 for the same normalization. We leave the exact value of $p_*$ and the best remainder constants undetermined. Daykin's separate conjecture (11) uses the smaller target $n/2$ and ranges over all real exponents.

## Why the estimates hold

For each triple $(a,b,c)$ we bound a rational function of $2a/(b+c)$ below by the difference of two functions on consecutive pairs plus a positive quadratic term. The differences cancel around the cycle. Sorting each triple and subdividing the gaps gives 10 regions for the logarithmic estimate and 14 for the power estimate. In every region the polynomial left after clearing positive denominators has nonnegative coefficients. The [paper](paper.tex) gives the exact substitutions and constants.

The lower bound on $p_*$ uses two geometric blocks. The first grows with a zero between successive positive entries. The second returns slowly to the initial scale. This adapts a [classical construction](https://arxiv.org/pdf/1509.01578#page=9). A finite example uses $T=(201/200)^{62}$ and $d=200/201$. Concatenate the pairs $(T^i,0)$ for $0\le i\le1000$ and the terms $T^{1000}d^\ell$ for $0\le\ell\le62001$. The result satisfies

$$
S_{17/16}<64003.45<64004=n.
$$

[Example.lean](Example.lean) proves the strict bound by comparing integer powers. The Python verifier enumerates all 64,004 cyclic windows. It factors out the largest term of each triple and checks the six ratios and their counts with exact fractions.

## Reproduce the checks

Use Git, Python 3.10 or later, and Lean via elan. The project pins Lean 4.36.0 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its dependencies. In a fresh clone, run

~~~sh
lake exe cache get
python check.py
python -m pip install -r requirements.txt
python verify.py
~~~

`check.py` checks the dependency revisions and compiles all ten modules in order with one Lean worker. It checks 29 axiom reports for `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](verification.txt) used `python check.py --packages PATH` with an existing matching Lake package tree. Lean does not read the CSV or use results from Python.

`verify.py` independently expands the rational formulas, checks the two degree-23 expansions and compares all 1,080 entries with [coefficients.csv](coefficients.csv). The first three columns contain monomial exponents. Each remaining column identifies a function, an increasing order of the entries and a sequence of gap subdivisions from Table I. Use `python verify.py --write` to regenerate the table. Use `bash build.sh` with pdfLaTeX and REVTeX 4.2 to build the PDF.

| Lean files | Statements and checks |
|---|---|
| [Scalar](Scalar.lean), [PowerScalar](PowerScalar.lean) | Logarithmic majorant and scalar lower bounds for entropy and real powers |
| [Certificate](Certificate.lean), [LocalBound](LocalBound.lean) | Polynomial identities, region coverage and local bounds |
| [LogShapiro](LogShapiro.lean) | `entropy_stability`, `daykin10` and `daykin10_eq` |
| [Power](Power.lean) | Power identity, `power_stability` and `power_eq` |
| [Blocks](Blocks.lean), [Tangent](Tangent.lean) | Closed walks, their cost, the limiting derivative and the logarithmic endpoint |
| [Threshold](Threshold.lean) | `required_exponent`, `threshold_bounds` and `threshold_iff` |
| [Example](Example.lean) | `finite_example` at length 64,004 |

## Scope and license

This AI-assisted note has not undergone peer review. The [search through 14 December 2026](PRIOR_ART.md) located no earlier match for the quantitative results in the sources examined. We make no priority claim. The bibliographic comparison and the correspondence of the historical wording with the formal statements require human review.

The code and formal proofs use [GPL-3.0-only](LICENSE). Third-party materials retain their original licenses.
