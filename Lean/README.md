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
