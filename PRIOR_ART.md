# Literature check and limits of the claims

**Search completed on 14 December 2026.** The original question and the normalized power problem both have a history. The material checked did not reveal an earlier all-length proof of Daykin's (10), the same two explicit remainder estimates, this interval for the critical exponent, or this particular example at $17/16$. This is a report of search coverage. We do not claim that (10) remained open until 2026 or that this is the first proof.

## Questions compared

In [D. E. Daykin, *Inequalities for certain cyclic sums*](https://doi.org/10.1017/S0013091500026985), *Proc. Edinburgh Math. Soc.* **17** (1971), 257–262, the [original scan](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0371DA1212D6293AFC8500DA9096BA8E/S0013091500026985a.pdf/div-class-title-inequalities-for-certain-cyclic-sums-div.pdf#page=2) sets the domain on p. 257 and states conjectures (10)–(13) on p. 258. On p. 259 Daykin deduces (10) for positive entries and $n\le10$ from the known Shapiro cases. The paper was received on 30 May 1970.

Write $r=2a/(b+c)$ for a triple of successive entries and $E=\sum((a-b)/(a+b))^2$ over the cycle. A match must respect the normalization, the power, the domain and the quantifier on the period. An earlier proof with no remainder would count as relevant for the original problem.

| Question | Target or conclusion |
|---|---|
| Daykin (10) | $\sum r\log r\ge0$. This project proves the stronger lower bound $E/3$ on every nonnegative cycle with all denominators positive. |
| Daykin (11) | $\sum r^p\ge n/2$ for positive entries and every real $p$. The counterexample in this project tests a larger target. |
| Universal normalized power | $\sum r^p\ge n$ for all cycles. This project gives $n+pE/360$ for $p\ge13/12$ and proves failure for every $1\le p<(\log(3/2)+1/3)/\log 2$. |
| Power of the unnormalized ratio | $\sum (r/2)^p\ge n/2$ translates to $\sum r^p\ge 2^{p-1}n$. This target agrees with $n$ only at $p=1$. |
| Daykin (12) and (13) | These use $(a+c)/(a+b)$. Our [companion project](https://github.com/HappyAny/daykin-cyclic-inequalities) uses related rational bounds and verification code. The local functions and polynomial certificates for $2a/(b+c)$ differ. |

## Citation trail

[OpenCitations](https://opencitations.net/index/api/v2/citations/doi:10.1017/s0013091500026985) returned six works citing Daykin. [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1017/s0013091500026985?fields=citations.title) returned two. The union had seven items with one overlap. A new [OpenAlex query](https://api.openalex.org/works?filter=cites:W4255460843) was rate-limited. The separate [OpenCitations search for Godunova and Levin](https://opencitations.net/index/api/v2/citations/doi:10.1007/bf01147447) returned Clausing's review. These counts describe the indexes at the time of the search.

| Citing work | Material checked | Relevance |
|---|---|---|
| [P. H. Diananda, *Some cyclic and other inequalities III*, 1973](https://doi.org/10.1017/S0305004100047484) | Cambridge extract | The exponent question with the $n/2$ target corresponds to (11). |
| [J. C. Boarder and D. E. Daykin, 1973](https://doi.org/10.1017/S0013091500009949) | Formulas (1)–(3) and tables in the paper | Cyclic ratios of linear forms with binary coefficients include the classical Shapiro sum up to scaling. |
| [Á. Elbert, 1973](https://doi.org/10.1007/BF02276104) | [First page](https://page-one.springer.com/pdf/preview/10.1007/BF02276104) and a later review | The available formula concerns an infimum for cyclic ratios. Later pages were unavailable. |
| [E. K. Godunova and V. I. Levin, 1973](https://doi.org/10.1007/BF01147447) | [Russian text](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=7260&what=fullt#page=8), Theorems 1–3 | Theorem 3 gives a sufficient power for the same target. Theorem 1 gives a more general method. See below. |
| [A. Clausing, 1992](https://doi.org/10.1007/978-3-0348-7565-3_3) | Abstract and bibliography | Review of the classical Shapiro inequality and the range of valid lengths. |
| [D. S. Mitrinović, J. E. Pečarić and A. M. Fink, 1993](https://doi.org/10.1007/978-94-017-1043-5_16) | Chapter overview and references | Source of further citations. The full chapter was unavailable for a theorem-by-theorem comparison. |
| [A. Czarnecki and G. Kiciński, 2020 preprint](https://arxiv.org/abs/2004.08882) | [Proposition 3.4](https://arxiv.org/pdf/2004.08882#page=8) and discussion citing Daykin | Uses powers of $r/2$ with target $n/2$. [Journal version](https://doi.org/10.4064/ap210119-6-9). |

## Closest quantitative comparison

[Godunova and Levin](https://doi.org/10.1007/BF01147447), *Math. Notes* **14** (1973), 735–741, Theorem 3 on p. 312 of the Russian original, equations (16)–(18), give the sufficient exponent $\lambda_0$ determined by

$$
1-3A_0=e^{-4A_0},\quad A_0>0,\qquad \lambda_0\log\lambda_0=2A_0,\quad \lambda_0>1.
$$

The numerical values are $A_0\approx0.1514649945$ and $\lambda_0\approx1.2694983331$. The difference $\lambda_0-13/12$ is approximately 0.186165. This comparison refers to that specific theorem. It does not identify the best intervening result.

For the logarithmic sum, the mixed derivative condition of their Theorem 1 warrants a separate check. On positive inputs put $x=\log(b/a)$, $y=\log(c/b)$ and $r=2e^{-x}/(1+e^y)$. Direct differentiation gives

$$
\partial_x\partial_y(r\log r)=r(2+\log r)\frac{e^y}{1+e^y}.
$$

This changes sign across $r=e^{-2}$. Subtracting a function of $x$ alone to account for the squared edge term does not change that derivative. The direct substitution thus fails the fixed-sign test. For $r^p$ the mixed derivative is positive for $p>0$, so the same objection does not apply. We have not excluded all indirect applications of this or other general theorems. The historical and numerical comparison here is separate from the Lean proof.

## Further sources and search limits

- [P. H. Diananda, 1977, pp. 173–174](https://sgmathsociety.org/smsmedley/Vol-05-3/Inequalities%20for%20some%20cyclic%20sums%28PH%20Diananda%29.pdf#page=3) discusses a sufficient power equal to the golden ratio and asks for the least threshold. See the [volume index](https://sgmathsociety.org/volume-5-1977/) and [Part IV, 1974](https://doi.org/10.1017/S0305004100048842), for which we used the published extract. The 1977 survey describes the state of the question at that time.
- [V. G. Drinfel'd, 1971](https://doi.org/10.1007/BF01316982) treats the classical first-power problem. [S. Sadov, 2015, p. 9](https://arxiv.org/pdf/1509.01578#page=9) displays a growing sparse block and a decreasing geometric block. We adapt that construction to the real power, account for the two joins exactly, and take two successive limits. The block idea predates this note.
- [Godunova and Levin, 1976](https://doi.org/10.1007/BF01155872) consider sharpness for linear ratios. Their [other 1976 study](https://doi.org/10.1007/BF01149930) discusses the twelve-term problem, and their [1982 paper](https://doi.org/10.1007/BF01137219) considers a parametric linear ratio.
- [Sadov, 2022](https://arxiv.org/abs/2212.05968) surveys extensions including a power mean in the denominator. [Sheremet, 2026](https://arxiv.org/abs/2606.05504) studies the Sadov constant and local spectral stability with varying window lengths. Here the denominator contains two terms, the power acts on the whole ratio and the remainder is global.
- We searched English and Russian descriptions, including Daykin's logarithmic analogue, Shapiro cyclic powers, the numerical endpoints, and the authors of the 1973 estimate. We checked arXiv, zbMATH and GitHub repository metadata using terms including “Shapiro cyclic inequality” and “Daykin Shapiro”.

Formula scans, inaccessible pages, books, translations, manuscripts, unindexed formal proofs, alternative normalizations and results that imply a claim indirectly can escape these searches. AI-assisted manuscript, pending independent review.
