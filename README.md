# An algebraic rate for uniform approximation of multipartite fractional clique thresholds

**[Qingyong Liu](https://orcid.org/0009-0005-9968-512X)** · Preprint v1.0.0 · 28 December 2026

[Read the PDF](paper.pdf) · [LaTeX source](paper.tex) · [GitHub release](https://github.com/thriller1982/multipartite-fractional-clique-thresholds/releases/tag/v1.0.0) · [Zenodo archive](https://doi.org/10.5281/zenodo.25710772)

## Main result

How well can graphs with exactly $m$ vertices in each part approximate the asymptotic threshold for fractional clique decompositions?

For balanced $r$-partite graphs, write $\widehat{\delta}_{K_r}^{*}$ for the asymptotic fractional decomposition threshold. Let $A_r(m)$ be the largest minimum partite degree among locally balanced graphs with $m$ vertices per part that admit no fractional $K_r$-decomposition. Set $A_r(m)=0$ if there are no such graphs. Local balance means that each vertex has the same number of neighbours in each of the other parts.

The paper proves that the worst approximation error over all numbers of parts satisfies

$$
E(m)=\sup_{r\ge 3}\left(\widehat{\delta}_{K_r}^{*}-\frac{A_r(m)}{m}\right)=o(m^{-1/2}).
$$

For $m\ge 64$, an explicit algebraic expression $f(m)$ satisfies $E(m)=\Theta(f(m))$ and $|E(m)-f(m)|=O(1/m)$. The latter estimate controls the error in approximating $E(m)$ by $f(m)$. Whether $E(m)$ itself is $O(1/m)$ remains open in this paper.

## Method

The formula uses polynomial moments on finite word spaces. The matrices can be very large. The proof of the uniform little-o bound combines compactness, stratified sampling and a correction of the sampled margins.

## Open Conjecture

**Uniform bounded gap.** Does a single constant bound the gap between the finite extremal degree and the asymptotic prediction, regardless of the number or size of the parts?

Consider $r$-partite graphs with $m$ vertices in each part. Require each vertex to have the same number of neighbours in every other part, and let the minimum of these degrees over all vertices be the minimum partite degree. A fractional $K_r$-decomposition assigns nonnegative weights to copies of $K_r$ so that the weights through each edge sum to one.

Let $A_r(m)$ be the largest minimum partite degree among such graphs with no fractional $K_r$-decomposition, or zero if none exist. Write $\widehat{\delta}_{K_r}^{*}=\limsup_{n\to\infty} A_r(n)/n$.

**Conjecture.** There is an absolute constant $C>0$ such that for all integers $r\ge 3$ and $m\ge 2$,

$$
0\le m\widehat{\delta}_{K_r}^{*}-A_r(m)\le C.
$$

A weaker version allows $C$ to depend on $r$ but still requires it to be independent of $m$.

## Citation

Qingyong Liu (2026). *An algebraic rate for uniform approximation of multipartite fractional clique thresholds*. Version 1.0.0. Zenodo. [doi:10.5281/zenodo.25710772](https://doi.org/10.5281/zenodo.25710772)

This AI-assisted preprint has not been peer reviewed. It is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
