/*
 * mini-cpbp, replacing classic propagation by belief propagation
 * Copyright (c)  2019. by Gilles Pesant
 *
 * Soules (2003) U^3 upper bound on the permanent of a nonnegative matrix.
 *
 * Extracted verbatim from AllDifferentDC on 2026-08-16 (same expressions, same
 * evaluation order, so the numbers are bit-identical) so that the offline
 * Phase 1 comparison and the solver run the *same* code rather than two copies
 * that can drift apart. See IMPLEMENTATION_LOG.md, 2026-08-16.
 *
 * 2026-08-19 amendment (TODO.md item 1): non-positive/NaN matrix entries are
 * skipped (counted in BeliefClampStats) instead of crashing on gamma[<0].
 * For valid nonnegative input the arithmetic remains bit-identical.
 *
 * 2026-11-28 amendment: ub3Faster takes the row sum without column val as the
 * sum of the other entries when val holds the row maximum, instead of
 * 1 - beliefs[i][val]. Rows sum to one only up to rounding (~1e-16), so for a
 * near-deterministic row (max 1 - 2^-52, the rest ~1e-18 each) 1 - max
 * overstated the rest by 60 % and rSum / rMax exceeded the column count:
 * gamma[n + 2] AIOOBE on SportsScheduling-26 (topo, LDS, wdegmxm). Rows whose
 * maximum is not in column val keep the old arithmetic bit for bit.
 */

package minicpbp.util;

public final class SoulesUB3 {

    private final double[] gamma;
    private final double[] rowMax;
    private final double[] rowMaxSecondBest;
    private final double[] rowSumWithoutMax; // one occurrence of rowMax left out

    public SoulesUB3(int n) {
        // precompute gamma function up to n+1, to account for small floating-point errors
        int gamma_threshold = 100; // value of n beyond which we approximate n!
        double factorial = 1.0;
        gamma = new double[n + 2];
        gamma[0] = 1.0;
        for (int i = 1; (i <= n + 1) && (i <= gamma_threshold); i++) {
            factorial *= (double) i;
            gamma[i] = Math.pow(factorial, 1.0 / ((double) i));
        }
        for (int i = gamma_threshold + 1; i <= n + 1; i++) {
            // from n>gamma_threshold, Stirling's formula is a decent approximation of factorial which will avoid intermediate overflow
            gamma[i] = (double) i / Math.E * Math.pow(2 * Math.PI * i, 1.0 / ((double) 2 * i));
        }
        rowMax = new double[n];
        rowMaxSecondBest = new double[n];
        rowSumWithoutMax = new double[n];
    }

    /**
     * permanent upper bound U^3 for nonnegative matrices (from Soules 2003)
     * for matrix m without row of var and column of val.
     * var = val = -1 gives the bound for the whole matrix.
     */
    public double ub3(double[][] beliefs, int var, int val, int dim, int nbDummyRows) {
        double U3 = 1.0;
        double rowSum, rowMx, tmp;
        int tmpFloor, tmpCeil;
        int dummyRowCount = nbDummyRows;

        for (int i = 0; i < dim; i++) {
            if (i != var) { // exclude row of var whose belief we are computing
                rowSum = rowMx = 0;
                for (int j = 0; j < dim; j++) {
                    tmp = beliefs[i][j];
                    if (j != val) { // exclude column of val whose belief we are computing
                        // 2026-08-19 (TODO.md item 1): U^3 is defined for
                        // NONNEGATIVE matrices only. Signed belief circuits
                        // upstream can leak -epsilon entries (cancellation);
                        // a negative rowSum indexed gamma[-8] and crashed.
                        // Treat non-positive/NaN entries as no support (their
                        // exact value is 0) — bit-identical for valid input:
                        // skipping `rowSum += 0.0` and a `> 0` compare
                        // changes nothing.
                        if (!(tmp > 0)) {
                            if (tmp != 0) BeliefClampStats.soulesEntrySkips++;
                            continue;
                        }
                        rowSum += tmp;
                        if (tmp > rowMx)
                            rowMx = tmp;
                    }
                }
                if (rowMx == 0)
                    return 0;
                tmp = rowSum / rowMx;
                tmpFloor = (int) Math.floor(tmp);
                tmpCeil = (int) Math.ceil(tmp);
                U3 *= rowMx * (gamma[tmpFloor] + (tmp - tmpFloor) * (gamma[tmpCeil] - gamma[tmpFloor]));
                if (dummyRowCount > 1) {
                    // that upper bound should be divided by (# dummy rows)!
                    U3 /= (double) dummyRowCount;
                    dummyRowCount--;
                }
            }
        }
        return U3;
    }

    public void precomputeRowMax(double[][] beliefs, int dim) {
        double tmp;
        for (int i = 0; i < dim; i++) {
            rowMax[i] = rowMaxSecondBest[i] = 0;
            for (int j = 0; j < dim; j++) {
                tmp = beliefs[i][j];
                if (tmp > rowMax[i]) {
                    rowMaxSecondBest[i] = rowMax[i];
                    rowMax[i] = tmp;
                } else if (tmp > rowMaxSecondBest[i]) {
                    rowMaxSecondBest[i] = tmp;
                }
            }
            double sum = 0;
            boolean maxSkipped = false;
            for (int j = 0; j < dim; j++) {
                tmp = beliefs[i][j];
                if (!maxSkipped && tmp == rowMax[i]) maxSkipped = true;
                else if (tmp > 0) sum += tmp;
            }
            rowSumWithoutMax[i] = sum;
        }
    }

    /**
     * Same bound as {@link #ub3} but assuming each row of beliefs sums to one;
     * requires {@link #precomputeRowMax} to have been called on this matrix.
     */
    public double ub3Faster(double[][] beliefs, int var, int val, int dim, int nbDummyRows) {
        double U3 = 1.0;
        double rSum, rMax, tmp;
        int tmpFloor, tmpCeil;
        int dummyRowCount = nbDummyRows;

        for (int i = 0; i < dim; i++) {
            if (i != var) { // exclude row of var whose belief we are computing
                if (rowMax[i] == beliefs[i][val]) {
                    // 1 - max loses the rest of the row to rounding when the
                    // row is near-deterministic (2026-11-28 amendment)
                    rSum = rowSumWithoutMax[i];
                    rMax = rowMaxSecondBest[i];
                } else {
                    rSum = 1.0 - beliefs[i][val]; // each row of m (beliefs) sums to one
                    if (rSum < 0) rSum = 0; // 2026-08-19: guard vs entries > 1 (see ub3)
                    rMax = rowMax[i];
                }
                if (!(rMax > 0))
                    return 0;
                tmp = rSum / rMax;
                tmpFloor = (int) Math.floor(tmp);
                tmpCeil = (int) Math.ceil(tmp);
                U3 *= rMax * (gamma[tmpFloor] + (tmp - tmpFloor) * (gamma[tmpCeil] - gamma[tmpFloor]));
                if (dummyRowCount > 1) {
                    // that upper bound should be divided by (# dummy rows)!
                    U3 /= dummyRowCount;
                    dummyRowCount--;
                }
            }
        }
        return U3;
    }
}
