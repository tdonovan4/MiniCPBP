package minicpbp.util;

import org.junit.Test;

import java.util.Arrays;

import static org.junit.Assert.assertEquals;

public class SoulesUB3Test {

    /**
     * Near-deterministic row taken from the SportsScheduling-26 crash
     * (topo, LDS, wdegmxm): 1 - max overstated the rest of the row and
     * ub3Faster indexed gamma[28] with n = 26. ub3Faster must agree with ub3,
     * which sums the row explicitly.
     */
    @Test
    public void nearDeterministicRowMatchesUb3() {
        double[] row = {0.9999999999999998, 5.252295423289035E-18, 4.160967511022385E-18,
                4.586331873483541E-18, 4.147650375823786E-18, 4.1446738720664276E-18,
                4.934767887832164E-18, 7.966938634298319E-18, 4.837280361910423E-18,
                6.946925790297998E-18, 7.163954435052699E-18, 7.825282223094115E-18,
                7.007568650869715E-18, 7.328066939600199E-18, 7.094674682657166E-18,
                6.846062930530369E-18, 6.7532224707339686E-18, 6.716046669938906E-18,
                5.314535705209587E-18, 4.752046345538267E-18, 4.780992109718802E-18,
                4.444845189624974E-18, 4.913446750252401E-18, 4.065790928806606E-18,
                4.921911189306017E-18, 0.0};
        int n = row.length;
        double[][] m = new double[n][n];
        for (double[] r : m) Arrays.fill(r, 1.0 / n);
        m[4] = row.clone();
        SoulesUB3 s = new SoulesUB3(n);
        s.precomputeRowMax(m, n);
        for (int val = 0; val < n; val++) {
            double expected = s.ub3(m, 1, val, n, 0);
            assertEquals("val " + val, expected, s.ub3Faster(m, 1, val, n, 0), 1e-9 * expected);
        }
    }
}
