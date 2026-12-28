# Lean verification of the approximation paper

This development uses Lean 4.37.0. CI checks the results listed in
[Audit.lean](Audit.lean). The unconditional theorem
[`Multipartite.mainResult`](UniformLimit.lean) proves the two-sided
comparison, additive error bound, lower bound and uniform little-o
limit in Theorem 1 of the [paper](../paper.pdf).
[Semantics.lean](Semantics.lean) checks the conclusions together
with the threshold, supremum and rate expanded. The proof uses
finite arguments in several places where the paper takes limits.

- [Threshold](Threshold.lean) defines the graph parameters, the
  asymptotic threshold via its epsilon condition, and both conjecture
  statements. It proves that projecting a fractional decomposition of a
  blow-up gives one on the original graph.
- [Gap](Gap.lean) proves the limsup and tail supremum identities, the
  fixed-constant equivalence of the two conjecture formulations, and
  the equivalent uniform error bound. The conjecture itself remains open.
- [Tail](Tail.lean) proves the exact value of $A_r(m)$ for $r>m$,
  the exact tail supremum $1/m$ and hence $E(m)\ge 1/m$ for $m\ge 2$.

From this directory run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Semantics.lean
lake env lean -DwarningAsError=true Audit.lean > audit.log
python3 audit.py audit.log
```

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Proof structure

[Tables](Tables.lean) defines the weighted extremal function and proves
the equivalence of representability and decomposition on binary tables.
[Moments](Moments.lean) defines the polynomial maps, moments, matrices,
trace profile and rate from the paper. [Match](Match.lean) proves the
norm estimates and the final comparison conditional on uniform decay
and finite score accuracy.

[Repair](Repair.lean) gives the linear correction with constant 17.
[Splitting](Splitting.lean), [Targets](Targets.lean) and [Network](Network.lean)
prove simultaneous rounding of the vertex targets and the tables. The
formal argument uses a dimension bound on the fractional support to obtain
a direction preserving both margins. [Rounding](Rounding.lean) proves
the dense case. [Obstruction](Obstruction.lean) supplies the remaining
baseline using a two-class weighted table and proves the full bound
$0\le W_r(n)-A_r(n)/n\le 33/n$ for $r\ge 3$ and $n\ge 64$.

[Midpoints](Midpoints.lean) proves the midpoint comparison conditional
on pointwise accuracy of the profiles. The transition window contains
at most one exceptional midpoint under those hypotheses.

[Chain](Chain.lean) proves the cloning inequality and the upper bound
$W_r(n)\le\widehat\delta^*_{K_r}$ for positive $n$ and $r\ge3$.
[Scale](Scale.lean) proves the binomial and exponential estimates.
[Profile](Profile.lean) derives profile accuracy from trace bounds.

[Palette](Palette.lean) uses $r-1$ colors to prove
$\widehat\delta^*_{K_r}-W_r(m)\le 3/r$ for $3\le r\le m$.
This handles $\varepsilon r\ge 3\sqrt m$ in the growing part count estimate.

[Boundary](Boundary.lean) proves $1-1/(r+1)\le\widehat\delta^*_{K_r}$
by counting collisions in a weighted table with $r-1$ labels.

[Gram](Gram.lean) proves trace comparison by rank-one elimination.
[Dimension](Dimension.lean) bounds the number of monomials by Q.
[Quadratic](Quadratic.lean) identifies the two quadratic forms with polynomial
square moments and derives TraceBounds from Formula.Comparisons.

[Mean](Mean.lean) and [Shrink](Shrink.lean) prove the correction in mean,
including the case of large errors. [Separation](Separation.lean) controls
the change in a separating functional. [Strata](Strata.lean) derives
FixedParts assuming the stratified sample exists. [DenseSample](DenseSample.lean)
proves simultaneous restoration of the margins for dense samples with
entry change bounded by $51\eta$ times the support table, followed by
representability when the new minimum exceeds $W_r(m)$.

[Closest](Closest.lean) replaces the separating-functional argument for
large part counts with minimization of a relative error over a compact set
of nonnegative clique weights. [PushMass](PushMass.lean) and [Glue](Glue.lean)
prove exact pair counts for the projection and for complementary halves.
[Copies](Copies.lean) and [ProjectBack](ProjectBack.lean) control uneven
multiplicities. [Halving](Halving.lean) iterates the splits with a cumulative
error bound. [Transfer](Transfer.lean) proves the growing-part estimate
assuming a simultaneous split with vanishing normalized discrepancy.

[Signs](Signs.lean) and [Packing](Packing.lean) use exponential weights
on rounded row sums to find two sign vectors at Hamming distance greater
than a quarter of the dimension. [Partial](Partial.lean) and
[Choice](Choice.lean) iterate this estimate. [PairSigns](PairSigns.lean)
turns the signs into equal complementary halves. [Discrepancy](Discrepancy.lean)
proves the split estimate with coefficient $2560(288/r)^{1/8}$, tending
to zero uniformly in the part size. Thus **Signs.growing** proves the
full GrowingParts estimate without hypotheses. This proof uses a different
coefficient from the paper.

[SquareRoot](SquareRoot.lean) gives the unconditional bound
$\sqrt m E(m)\le 40960005$ for $m\ge64$. This is a big-O result.
The little-o estimate follows separately in [UniformLimit](UniformLimit.lean).

[Urn](Urn.lean), [Positive](Positive.lean) and [StrictMoment](StrictMoment.lean)
prove full support and positivity of the polynomial moment functional by
tilting monomials. [Fibers](Fibers.lean) and [Formal](Formal.lean) prove
that the two-position fibers span the coordinates indexed by $J$ and that
a nonzero coefficient vector yields a nonzero polynomial.
[Definite](Definite.lean) proves strict positivity and invertibility of
$G_t$ and positive semidefiniteness of $H$. [Semantics](Semantics.lean)
checks the types of unconditional results and conditional reductions in CI.

[Interior](Interior.lean) proves $0 < p_{r,n}(t) < 1$.
[Projection](Projection.lean), [Blocks](Blocks.lean) and
[PairProjection](PairProjection.lean) verify self-adjointness, idempotence
and preservation of mass for the projection in the paper. Together with
[Flatten](Flatten.lean) they prove that the flattening map takes the
simplex into the fixed points of the projection on the simplex and
give its exact formula on those fixed points.

[FiniteHull](FiniteHull.lean), [Marginal](Marginal.lean),
[Prices](Prices.lean) and [Cover](Cover.lean) prove the first geometric
inclusion, including equality at the weighted threshold. The upper
moment ratio then follows from a polynomial maximum estimate on the
simplex.

[Anchors](Anchors.lean) and [TargetsJ](TargetsJ.lean) construct a
signed realization on the coordinate set J. [Cone](Cone.lean),
[Trim](Trim.lean), [ZeroTable](ZeroTable.lean) and [Tight](Tight.lean)
produce a separating functional with a quantitative margin.
[Evaluation](Evaluation.lean), [Amplified](Amplified.lean) and
[Witness](Witness.lean) prove the lower geometric witness estimate.
[PowersJ](PowersJ.lean) and [DegreesJ](DegreesJ.lean) verify that
the powered witness belongs to the prescribed monomial family and
give the exact degree bounds used in [MomentBound](MomentBound.lean).


[SphereMean](SphereMean.lean) proves rotation invariance for spherical
averages. [Coefficients](Coefficients.lean) and [SphereMoments](SphereMoments.lean)
identify the polynomial moment with spherical averaging after squaring
the coordinates. [Orthogonal](Orthogonal.lean), [Frame](Frame.lean),
[Features](Features.lean) and [Substitute](Substitute.lean) establish
the dimension estimate and the rotated polynomial expansion.
[Maximum](Maximum.lean) proves the simplex maximum inequality, both
moment ratios and the unconditional comparison with the explicit rate.


[DrawMean](DrawMean.lean) proves the variance identity for independent
choices in different strata. [Cloud](Cloud.lean) checks the expected
pairing and the row variance. [RowBound](RowBound.lean) proves the
mean error estimate and chooses a simultaneous draw. The finite argument
in [Families](Families.lean) derives Sample.Stratified from a supply
of balanced finite populations with arbitrarily small within-stratum
mean square variation.

[StrictThreshold](StrictThreshold.lean) proves that the threshold is
strictly below one for every fixed part count. The proof projects a
signed correction to the clique indicator, bounds the mass removed
on noncliques and applies the relative error contraction. This step
does not require any hypothesis about sampling populations.

[Touching](Touching.lean) constructs positive representable tables
arbitrarily close to the threshold with a nonzero supporting price.
[NormalizedBoundary](NormalizedBoundary.lean) obtains a perturbation
by minimizing weighted absolute cost and extending a functional by
Hahn–Banach. [RowTest](RowTest.lean) proves the direction preserves
row balance. [WitnessSample](WitnessSample.lean) proves the exact
negative pairing after perturbation and bounds the total weighted
absolute cost by one. This estimate concerns a sum over edges.

[PrefixCost](PrefixCost.lean) and [CheapWord](CheapWord.lean) prove
a finite selection inequality with forbidden sets and pair penalties.
[NegativeEdge](NegativeEdge.lean) applies it with two coordinates fixed.
It bounds the negative part of an edge price in terms of the incident
weighted absolute row sums and the global weighted absolute sum.

[BoundedPrices](BoundedPrices.lean) proves the pointwise price bound
uniformly over all targets below the threshold for each fixed r.
[Saturation](Saturation.lean) shows equality on each edge in the
weighted norm estimate. This allows the perturbation itself to
control row deviations via [LowerLink](LowerLink.lean) and
[ConditionalLink](ConditionalLink.lean).

[Coarse](Coarse.lean) gives a finite energy increment argument for
the coarse partition. [WeakTiles](WeakTiles.lean) bounds the number
of additional cuts needed for rectangle tests. [Counting](Counting.lean)
controls word products under this refinement. [SoftTiles](SoftTiles.lean)
bounds the pairing loss from aggregating prices by exponential averages.

[Arrangement](Arrangement.lean) orders labels by their coarse cells
and cuts a replicated list into equally sized strata. [Width](Width.lean)
bounds the error at cell boundaries. [PlanWord](PlanWord.lean) shows
that averaging over independent draws recovers the original word law.
[PricePenalty](PricePenalty.lean) restores all clique inequalities on
each sample. [PriceMean](PriceMean.lean) bounds the cost of this repair.

[DrawSafe](DrawSafe.lean) chooses a sample controlling both cost and
row errors. [UniformLimit](UniformLimit.lean) proves the stratified
sample assertion directly, combines the fixed and growing cases and
derives the main theorem. The separate sufficient condition
`Sample.Sampling.Families` is unused in this deduction.
