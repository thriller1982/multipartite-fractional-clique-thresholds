# An algebraic rate for uniform approximation of multipartite fractional clique thresholds

**[Qingyong Liu](https://orcid.org/0009-0005-9968-512X)** · Preprint v1.0.1 · 28 December 2026

[Read the PDF](paper.pdf) · [LaTeX source](paper.tex) · [GitHub release](https://github.com/thriller1982/multipartite-fractional-clique-thresholds/releases/tag/v1.0.1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25716179)

## Main result

How well can graphs with exactly $m$ vertices in each part approximate the asymptotic threshold for fractional clique decompositions?

Consider an $r$-partite graph with $m$ vertices per part. Each vertex must have the same number of neighbours in every other part. The minimum of these numbers over all vertices is the minimum partite degree. A fractional $K_r$-decomposition assigns nonnegative weights to cliques of order $r$ so that the weights through each edge sum to one.

Let $A_r(m)$ be the largest minimum partite degree among such graphs with no fractional $K_r$-decomposition, or zero if none exist. The asymptotic threshold is $\widehat{\delta}_{K_r}^{*}=\limsup_{n\to\infty} A_r(n)/n$.

The paper proves that the worst approximation error over all numbers of parts satisfies

$$
E(m)=\sup_{r\ge 3}\left(\widehat{\delta}_{K_r}^{*}-\frac{A_r(m)}{m}\right)=o(m^{-1/2}).
$$

For $m\ge 64$, an explicit algebraic expression $f(m)$ satisfies $E(m)=\Theta(f(m))$ and $|E(m)-f(m)|=O(1/m)$. Whether $E(m)$ itself is $O(1/m)$ remains open in this paper.

## Method

The formula uses polynomial moments on finite word spaces. The matrices can be very large. The proof of the uniform little-o bound combines compactness, stratified sampling and a correction of the sampled margins.

## Lean verification

[Lean 4.37.0 proof and build instructions](Lean/README.md) · [Main theorem](Lean/UniformLimit.lean) · [Statement checks](Lean/Semantics.lean)

The Lean proof covers the main theorem, including the uniform little-o limit. It uses a finite partition and sampling argument for fixed part counts. The bounded gap conjecture remains open.

## Uniform bounded gap conjecture

There is an absolute constant $C>0$ such that for all integers $r\ge 3$ and $n\ge m\ge 2$,

$$
A_r(m)\ge \frac{m}{n}A_r(n)-C.
$$

Equivalently, $0\le m\widehat{\delta}_{K_r}^{*}-A_r(m)\le C$ for all $r\ge 3$ and $m\ge 2$. The [last page of the paper](paper.pdf#page=19) proves the equivalence.

**Corollary.** The $(r-1)$-colour construction gives $A_r(m)\ge m-\lceil m/(r-1)\rceil$, so

$$
0\le m\widehat{\delta}_{K_r}^{*}-A_r(m)\le \left\lceil\frac{m}{r-1}\right\rceil.
$$

Thus $r=o(m)$ along any sequence on which the gap tends to infinity.

**Historical context.** [Montgomery (2016, Conjecture 1.3)](https://arxiv.org/pdf/1603.01039#page=4) proposed $1-1/(r+1)$ as the threshold for fractional $K_r$-decompositions of balanced $r$-partite graphs. [Delcourt et al. (2025)](https://arxiv.org/abs/2508.20819) disproved this prediction for every $r\ge 4$. [Longbrake et al. (2026)](https://arxiv.org/abs/2611.08432) improved the general asymptotic upper bound. The uniform bounded gap conjecture asks how closely finite extremal degrees approximate the asymptotic threshold without assuming its exact value.

## Citation

Qingyong Liu (2026). *An algebraic rate for uniform approximation of multipartite fractional clique thresholds*. Version 1.0.1. Zenodo. [doi:10.5281/zenodo.25716179](https://doi.org/10.5281/zenodo.25716179)

This AI-assisted preprint has not been peer reviewed. It is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
