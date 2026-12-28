"""Check the axiom reports printed by Audit.lean in the CI job."""
from pathlib import Path
import re
import sys

expected = set("""A_le le_A ratioBounds deflate inflateDegree A_inflate inflateRatio frequentBound admissible_iff ratio_le threshold_le threshold_one threshold_limsup threshold_tail gap_nonneg gap_le E_le scaledGap fixedConstant conjectureEquivalence conjectureRate complete_decomp A_strict colorDegree largeParts largeRatio tailUpper tailLower tailSupremum errorLower uniformUpper binary_iff binary_avg W_bounds ratio_le_W Formula.score_nonneg Formula.rate_lower Formula.gramSymm rootBound lowerScore upperScore comparisonOfAdditive uniform_eps rateBound matchScores mainReduction joinRanges uniformOfSampling scoreOfMoments rateReduction Correction.overlapBound Correction.rowExact Correction.colExact Correction.entryBound Correction.linearity Correction.repair endpoint roundBox twoFractional activeCard directionOfRank binaryRounding totalsDirection roundTotals mixWeights weights_iff netRecover netDegrees networkRounding stableRepair denseRounding midpointCount profileCost stepSum midpointComparison sharpOnGrid momentOfProfile witnessBad baseline rounding cloneAvg collapse cloneW W_le_threshold remaining Formula.sizes Formula.qBounds Formula.lBound Formula.amplification Formula.amplifyQ traceProfile profileFromTrace fromTrace paletteDegree paletteBound paletteGap growingOfMiddle assemble diagonalBad thresholdLower Gram.remove Gram.traceRank Gram.tracePositive Gram.strictPositive Gram.determinant Gram.inversePositive Gram.traceUpper Gram.traceLower Formula.supportSize Formula.twiceSupport Formula.lowerChoose Formula.monomialCount Formula.momentExpand Formula.quadratic Formula.traceOfComparisons Sample.mono Sample.const Sample.sub Sample.add Sample.scale Sample.absMean Sample.commute Sample.deviation Sample.shift Sample.balance Sample.keepBounds Sample.shrink Sample.meanRepair Sample.dualNonneg Sample.valueChange Sample.repairCertificate Sample.fixedOfStrata Sample.equalize Sample.densePair Sample.denseRestore Sample.denseOutcome paletteFloor Transfer.cap Transfer.compactCandidates Transfer.closest Transfer.pairSum Transfer.contract Transfer.pushPos Transfer.pushPair Transfer.pushInjective Transfer.pushMissing Transfer.pairLinear Transfer.branchInjective Transfer.coin Transfer.glue Transfer.labelBound Transfer.freqBound Transfer.countSum Transfer.pullAvg Transfer.fiberSum Transfer.fiberPair Transfer.rescale Transfer.projectBack Transfer.budget Transfer.sizesEq Transfer.descend Transfer.denseTransfer Transfer.scaling Transfer.growingOfDiscrepancy Transfer.combine""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text(encoding="utf-8")
seen = set()
for name, deps in re.findall(r"'Multipartite\.([\w.]+)' depends on axioms: \[([^\]]*)\]", log):
    unexpected = {s.strip() for s in deps.split(",")} - allowed
    if unexpected:
        sys.exit(f"Unexpected dependencies for {name}: {unexpected}")
    seen.add(name)
if expected != seen:
    sys.exit(f"Audit mismatch: {expected ^ seen}")
print(f"Checked {len(seen)} lemma reports.")
