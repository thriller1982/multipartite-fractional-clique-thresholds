# Partial Lean verification of the approximation paper

This development uses Lean 4.37.0. CI checks the results listed in
[Audit.lean](Audit.lean). The full rate theorem is still pending.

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
lake env lean -DwarningAsError=true Audit.lean > audit.log
python3 audit.py audit.log
```

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Remaining proof obligations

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

[Reduction](Reduction.lean) proves a conditional implication to the
full statement. RoundingBound is now proved. Three obligations remain.

| Hypothesis | Required result |
| --- | --- |
| FixedParts | Improve the sampling error for each fixed part count |
| GrowingParts | Bound the scaled sampling error uniformly for large part counts |
| MomentBound | Establish the matrix profile estimates used in the midpoint argument |

Positive definiteness of the moment matrix also remains to be checked.
A successful CI run does not establish the outstanding hypotheses.
