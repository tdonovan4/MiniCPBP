package launch;

import java.io.File;

import minicpbp.search.*;
import minicpbp.util.Log;
import java.util.HashMap;
import java.util.Map;
import java.io.FileNotFoundException;
import java.io.PrintWriter;
import java.util.*;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.function.Predicate;
import java.util.function.Supplier;
import java.util.stream.Collectors;

import minicpbp.engine.core.IntVar;
import minicpbp.engine.core.Solver;
import minicpbp.util.Procedure;
import minicpbp.util.SolutionDistribution;
import minicpbp.util.exception.InconsistencyException;
import model.ModelFormatFrontend;
import org.apache.commons.cli.CommandLine;
import org.apache.commons.cli.CommandLineParser;
import org.apache.commons.cli.DefaultParser;
import org.apache.commons.cli.HelpFormatter;
import org.apache.commons.cli.Option;
import org.apache.commons.cli.Options;
import org.apache.commons.cli.ParseException;

import xcsp.XCSP;
import fzn.FZN;

import static minicpbp.cp.BranchingScheme.*;
import static minicpbp.cp.BranchingScheme.domWdeg;
import static minicpbp.cp.Factory.*;

public class SolveXCSPFZN {
    public enum BranchingHeuristic {
		FFRV, // first-fail, random value
		MXMS, // maximum marginal strength
		MNMS, // minimum marginal strength
		MXM, // maximum marginal
		MNM, // minimum marginal
		MNE, //minimum entropy
		WDEGIMP, //dom-wdeg variable, impact-based value (Refalo 2004), BP off
		WDEGPROM, //dom-wdeg variable, look-ahead promise value (Geelen 1992), BP off
		WDEGMAXSD, //dom-wdeg variable, maxSD value (Pesant et al. 2012) from one cold flood BP iteration
		WDEGTB, //dom-wdeg variable, ties broken by min entropy over the marginals before BP (minicpbp.tb.tol), max-marginal value
		MNEPRE, //minimum entropy over the marginals before BP, BP rooted there, value by max marginal after BP
		MNERTB, //minimum entropy, uniform random tie-break among equal-entropy variables (probe N, BP_PROBE_PROTOCOL amendments 10/10a)
		IE, //impact entropy
		MIE, //min-entropy followed by impact entropy after first restart,
		MNEBW, //min-entropy with biased wheel value selection
		WDEG, //dom-wdeg
		WDEGMXM, //dom-wdeg variable selection + max-marginal value selection, BP kept ON (probe O, BP_PROBE_PROTOCOL amendment 11)
		WDEGRV, //dom-wdeg variable selection + uniform random value selection, no BP -- the unbiased value-rule control (N7, VALUE_ISOLATION_EXPERIMENT.md W4)
		WDEGCNT, //dom-wdeg variable selection + value ordering by the incident counting constraints' solution densities, no BP (MDD_COUNTING_PLAN.md amendment A5)
		IBS, //impact-based search
		WDEGGATE, //dom-wdeg variable selection + max-marginal value where a producer reaches the variable (root ReachProbe), smallest value and no BP elsewhere
	}

	private static Map<String, BranchingHeuristic> branchingMap = new HashMap<String, BranchingHeuristic>() {
		private static final long serialVersionUID = 4936849715939593675L;
		{
			put("first-fail-random-value", BranchingHeuristic.FFRV);
			put("max-marginal-strength", BranchingHeuristic.MXMS);
			put("min-marginal-strength", BranchingHeuristic.MNMS);
			put("max-marginal", BranchingHeuristic.MXM);
			put("min-marginal", BranchingHeuristic.MNM);
			put("min-entropy", BranchingHeuristic.MNE);
			put("min-entropy-rtb", BranchingHeuristic.MNERTB);
			put("min-entropy-pre", BranchingHeuristic.MNEPRE);
			put("dom-wdeg-entropy-tie", BranchingHeuristic.WDEGTB);
			put("dom-wdeg-impact-value", BranchingHeuristic.WDEGIMP);
			put("dom-wdeg-promise", BranchingHeuristic.WDEGPROM);
			put("dom-wdeg-maxsd", BranchingHeuristic.WDEGMAXSD);
			put("impact-entropy", BranchingHeuristic.IE);
			put("impact-min-entropy", BranchingHeuristic.MIE);
			put("min-entropy-biased", BranchingHeuristic.MNEBW);
			put("dom-wdeg", BranchingHeuristic.WDEG);
			put("dom-wdeg-max-marginal", BranchingHeuristic.WDEGMXM);
			put("dom-wdeg-random-value", BranchingHeuristic.WDEGRV);
			put("dom-wdeg-count-value", BranchingHeuristic.WDEGCNT);
			put("impact-based-search", BranchingHeuristic.IBS);
			put("dom-wdeg-gated-max-marginal", BranchingHeuristic.WDEGGATE);
		}
	};

	public enum TreeSearchType {
		DFS, LDS, DFSR
	}

	private static Map<String, TreeSearchType> searchTypeMap = new HashMap<String, TreeSearchType>() {
		private static final long serialVersionUID = 8428231233538651558L;

		{
			put("dfs", TreeSearchType.DFS);
			put("lds", TreeSearchType.LDS);
		}
	};

	private Solver minicp = makeSolver();

	// Tracing flags
	private boolean traceBP = false;
	private boolean traceSearch = false;
	private boolean traceEntropy = false;

	// Required params
	private String inputStr;
	private BranchingHeuristic heuristic;
	private int timeout;

	// Optional Params
	private TreeSearchType searchType = TreeSearchType.DFS;
	private boolean checkSolution = false;
	private String statsFileStr = "";
	private String solFileStr = "";
	private int maxIter = 10;
	private boolean restart = false;
	private int nbFailCutoff = 100;
	private boolean scaleCutoff = false;
	private double restartFactor = 1.5;
	private boolean initImpact = false;
	private boolean enumerateSolutions = false;
	private IntVar[] priorityVars = new IntVar[0];

	/**
	 * INTENTIONALLY INERT (BP_COST_PROFILE.md 1.4 / Part 4 item 4). Damping is
	 * decided by {@code MiniCP.BPtuneDamping} at the root, and whatever factor
	 * it lands on stays in force for the whole search; this setter was never
	 * forwarded to the solver ({@code minicp.setDamp} call deliberately absent
	 * from {@code solve()}). Kept so existing harness callers compile, and
	 * documented so nobody believes {@code damp(false)} disables damping.
	 * Forwarding it would change every measured arm's behaviour and therefore
	 * requires a registered protocol and new campaigns, not a reconnect.
	 */
	private boolean damp = false;
	private double dampingFactor = 0.5;

	// TODO: unused fields, figure out if we want to keep them
	private boolean traceNbIter = false;
	private double variationThreshold = -Double.MAX_VALUE;
	private boolean dynamicStopBP = false;


	public void solve(ModelFormatFrontend frontend) {
		long t0 = System.currentTimeMillis();
		// the time limit, tested at every node without a clock read
		final minicpbp.search.Deadline timeUp = new minicpbp.search.Deadline(t0 + timeout * 1000L);

		minicp.setTraceBPFlag(traceBP);
		minicp.setTraceSearchFlag(traceSearch);
		minicp.setTraceEntropyFlag(traceEntropy);
		minicp.setMaxIter(maxIter);
		// TODO: check if these should be commented out or removed
//		minicp.setDamp(damp);
//		minicp.setDampingFactor(dampingFactor);
//		minicp.setDynamicStopBP(dynamicStopBP);
//      minicp.setTraceNbIterFlag(traceNbIter);
//		minicp.setVariationThreshold(variationThreshold);

		Runnable earlyReturnSummary = () -> {
			SearchStatistics stats = new SearchStatistics();
			stats.setCompleted();
			frontend.onNoSolutionFound(stats);
			frontend.printStats(stats, statsFileStr, 0L, -1, "");
		};

		if (frontend.hasFailed()) {
			frontend.onPreInitFail();
			earlyReturnSummary.run();
			return;
		}
		frontend.initModel();
		if (frontend.hasFailed()) {
			earlyReturnSummary.run();
			return;
		}

		IntVar[] decisionsVars = frontend.getDecisionVars();
		priorityVars = frontend.getPriorityDecisionVars();

		// 2026-08-18: a constraint-free instance (seen from a pycsp3
		// mis-compilation that emits variables but no constraints) leaves
		// mapVar empty and used to crash the branching heuristics with an
		// ArrayIndexOutOfBoundsException; fail with a diagnosis instead.
		if (decisionsVars.length == 0) {
			System.out.println("status: UNSUPPORTED");
			Log.info("c no branching variables (constraint-free or unparsed instance); not searching");
			return;
		}

		if (scaleCutoff) {
			nbFailCutoff = nbFailCutoff * decisionsVars.length;
		}

		boolean extractSolutionStr = checkSolution || (!Objects.equals(solFileStr, ""));
		AtomicBoolean foundSolution = new AtomicBoolean(false);
		List<String> solutionStrs = new ArrayList<>();
		SolutionDistribution trueMarginals = new SolutionDistribution();

		Supplier<Search> searchSupplier = () -> {
			Search search = null;
			switch (heuristic) {
				case FFRV:
					minicp.setMode(Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> firstFailRandomVal(vs)));
					break;
				case MXMS:
					search = makeSearch(phased(decisionsVars, vs -> maxMarginalStrength(vs)));
					break;
				case MXM:
					search = makeSearch(phased(decisionsVars, vs -> maxMarginal(vs)));
					break;
				case MNMS:
					search = makeSearch(phased(decisionsVars, vs -> minMarginalStrength(vs)));
					break;
				case MNM:
					search = makeSearch(phased(decisionsVars, vs -> minMarginal(vs)));
					break;
				case MNE:
					search = makeSearch(phased(decisionsVars, vs -> minEntropy(vs)));
					break;
				case WDEGIMP:
					minicp.setMode(Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> domWdegImpactValue(vs)));
					break;
				case WDEGPROM:
					minicp.setMode(Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> domWdegPromiseValue(vs)));
					break;
				case WDEGMAXSD:
					search = makeSearch(phased(decisionsVars, vs -> domWdegMaxSDValue(vs)));
					break;
				case WDEGTB:
					search = makeSearch(phased(decisionsVars, vs -> domWdegEntropyTieBreak(
							Double.parseDouble(System.getProperty("minicpbp.tb.tol", "0")), vs)));
					break;
				case MNEPRE:
					search = makeSearch(phased(decisionsVars, vs -> minEntropyPre(vs)));
					break;
				case MNERTB:
					// probe N (BP_PROBE_PROTOCOL amendments 10/10a): min entropy with a
					// uniform random tie-break among variables whose entropy agrees to
					// 2 decimals. Seed it with -Dminicpbp.seed; absent that property the
					// solver RNG is new Random() and the run is unreproducible.
					// NOTE: minEntropyRandomTieBreak does not call setBranchingOrder, so
					// stopRule=decision would sample the deterministic heuristic's
					// decision. Ship-stop arms only until that is fixed.
					search = makeSearch(phased(decisionsVars, vs -> minEntropyRandomTieBreak(vs)));
					break;
				case IE:
					search = makeSearch(phased(decisionsVars, vs -> impactEntropy(vs)));
					if (initImpact)
						search.initializeImpact(decisionsVars);
					break;
				case IBS:
					minicp.setMode(Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> impactBasedSearch(vs)));
					search.initializeImpactDomains(decisionsVars);
					break;
				case MIE:
					search = makeDfs(minicp, phased(decisionsVars, vs -> minEntropyRegisterImpact(vs)),
							phased(decisionsVars, vs -> impactEntropy(vs)));
					if (initImpact)
						search.initializeImpact(decisionsVars);
					break;
				case MNEBW:
					search = makeSearch(phased(decisionsVars, vs -> minEntropyBiasedWheelSelectVal(vs)));
					break;
				case WDEG:
					// -Dexp.forceSBP=true keeps belief propagation ON under the
					// deterministic dom/wdeg tree (BP_COST_PROFILE.md Part 0). BP never
					// removes a value (MiniCP.actOnZeroOneBelief=false), so SP and SBP
					// explore a byte-identical tree and the wall-clock difference is
					// exactly the price of BP. Default unchanged (SP).
					minicp.setMode(Boolean.getBoolean("exp.forceSBP") ? Solver.PropaMode.SBP : Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> domWdeg(vs)));
					break;
				case WDEGCNT:
					// amendment A5 (MDD_COUNTING_PLAN.md §6.3): SP mode, no BP; the value
					// comes from the incident ValueCounter constraints (Cumulative)
					minicp.setMode(Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> domWdegCountValue(vs)));
					break;
				case WDEGRV:
					// N7 (VALUE_ISOLATION_EXPERIMENT.md, W4): the unbiased value-rule
					// control. Same variable rule as WDEG and WDEGMXM, same PropaMode.SP
					// and the same nbFailCutof scaling as WDEG, so the ONLY difference
					// from the dom-wdeg baseline is xs.randomValue() in place of
					// xs.min(). Seeded: pass -Dminicpbp.seed or the run is
					// unreproducible.
					minicp.setMode(Solver.PropaMode.SP);
					search = makeSearch(phased(decisionsVars, vs -> domWdegRandomValue(vs)));
					break;
				case WDEGMXM:
					// probe O (BP_PROBE_PROTOCOL amendment 11): dom/wdeg variable
					// selection with max-marginal value selection. BP mode is left ON
					// deliberately — BP's only job here is the branched variable's
					// marginal (value selection); variable selection needs no BP.
					// Same nbFailCutof scaling as WDEG (unused under LDS and plain DFS),
					// so that a restart comparison gives both value rules the same schedule.
					// -Dminicpbp.bp.valueCache=true: reuse BP's value at nodes LDS
					// revisits (BPValueCache), skipping BP there
					// -Dminicpbp.bp.flatBackoff=eps: skip BP while it keeps returning
					// flat marginals (FlatBackoff), smallest value meanwhile
					if (Double.parseDouble(System.getProperty("minicpbp.bp.flatBackoff", "0")) > 0) {
						minicpbp.search.FlatBackoff backoff = new minicpbp.search.FlatBackoff(
								Double.parseDouble(System.getProperty("minicpbp.bp.flatBackoff")),
								Integer.getInteger("minicpbp.bp.flatBackoffMax", 64));
						minicp.setBPGate(backoff);
						minicpbp.util.GateStats.reset();
						minicpbp.util.GateStats.detail = backoff::summary;
						search = makeSearch(phased(decisionsVars, vs -> domWdegFlatBackoffValue(backoff, vs)));
					} else if (Boolean.getBoolean("minicpbp.bp.valueCache")) {
						minicpbp.search.BPValueCache cache = new minicpbp.search.BPValueCache(minicp.getStateManager());
						minicp.setBPGate(cache);
						minicpbp.util.GateStats.reset();
						minicpbp.util.GateStats.detail = cache::summary;
						search = makeSearch(phased(decisionsVars, vs -> domWdegCachedMaxMarginalValue(cache, vs)));
					} else
						search = makeSearch(phased(decisionsVars, vs -> domWdegMaxMarginalValue(vs)));
					break;
				case WDEGGATE: {
					// data_thomas/RESEARCH_PLAN.md WP3 item 2, static version: the
					// probe runs once at the root, before any BP invocation, and its
					// time counts in the run's
					// -Dminicpbp.gate.mode: root (reach computed once by the root
					// probe) or r1 | links | r2any (decision-time LocalGate, phase A)
					minicpbp.util.GateStats.reset();
					String gateMode = System.getProperty("minicpbp.gate.mode", "root");
					if (gateMode.equals("root")) {
						minicpbp.engine.core.ReachProbe.Result probe = minicpbp.engine.core.ReachProbe.run(minicp);
						java.util.function.Predicate<IntVar> gate = probe::reached;
						minicpbp.util.GateStats.probe = probe.summary();
						minicpbp.util.GateStats.branchVars = (int) Arrays.stream(decisionsVars).filter(v -> !v.isBound()).count();
						minicpbp.util.GateStats.reachedBranchVars = probe.reachedAmong(decisionsVars);
						minicp.setBPGate(gate);
						search = makeSearch(phased(decisionsVars, vs -> domWdegGatedMaxMarginalValue(gate, vs)));
					} else {
						minicpbp.engine.core.LocalGate gate = new minicpbp.engine.core.LocalGate(minicp,
								minicpbp.engine.core.LocalGate.Mode.valueOf(gateMode.toUpperCase()),
								minicpbp.engine.core.ReachProbe.LINK_MIN);
						minicpbp.util.GateStats.probe = "local";
						minicpbp.util.GateStats.detail = gate::summary;
						minicp.setBPGate(gate);
						search = makeSearch(phased(decisionsVars, vs -> domWdegGatedMaxMarginalValue(gate::verdictFor, vs)));
					}
					break;
				}
				default:
					Log.info("unknown search strategy");
					System.exit(1);
			}

			search.onSolution(() -> {
				foundSolution.set(true);
				String solutionStr = frontend.getSolutionStr(extractSolutionStr);
				if (enumerateSolutions) {
					solutionStrs.add(solutionStr);
					trueMarginals.addSolution(decisionsVars);
				} else {
					// No need to keep other solutions, only keep latest
					solutionStrs.add(0, solutionStr);
				}
			});

			return search;
		};

		SearchStatistics stats;
		Predicate<SearchStatistics> limit;
		Objective obj;

		Search search = null;
		switch (frontend.getGoal()) {
			//find a solution that maximize the cost function
			case MAX:
				try {
					search = searchSupplier.get();
				} catch (InconsistencyException ignored) {
					// Do we consider this a pre init fail?
					earlyReturnSummary.run();
					return;
				}
				limit = ss -> timeUp.passed();
				obj = minicp.minimize(frontend.getObjectiveVar());
				if(!restart) {
					stats = search.optimize(obj, limit);
				} else {
					stats = search.optimizeRestarts(obj, limit, nbFailCutoff, restartFactor);
				}
				break;
			//find a solution that minimize the cost function
			case MIN:
				try {
					search = searchSupplier.get();
				} catch (InconsistencyException ignored) {
					// Do we consider this a pre init fail?
					earlyReturnSummary.run();
					return;
				}
				limit = ss -> timeUp.passed();
				obj = minicp.minimize(frontend.getObjectiveVar());
				if(!restart) {
					stats = search.optimize(obj, limit);
				} else {
					stats = search.optimizeRestarts(obj, limit, nbFailCutoff, restartFactor);
				}
				break;
			default:
				long phase1Props = Long.getLong("minicpbp.combo.phase1Props", 0L);
				// If using combo with the first phase, the second phase's heuristic is not yet created to avoid
				// an additional root propagation
				if (phase1Props <= 0) {
					try {
						search = searchSupplier.get();
					} catch (InconsistencyException ignored) {
						// Do we consider this a pre init fail?
						earlyReturnSummary.run();
						return;
					}
				}

				limit = ss -> (timeUp.passed() || (!enumerateSolutions && foundSolution.get()));
				//find a solution that satisfies all constraints without restart
				if(!restart) {
					// combined search (RESEARCH_PLAN.md, "P4b/P4c"): phase 1 is the configured search, cut after
					// minicpbp.combo.switchFrac of the time budget (and/or by minicpbp.lds.maxPassBudget); phase 2 is
					// an exhaustive search, min value + plain DFS with BP off, from scratch for the rest of the budget,
					// with fresh dom/wdeg weights unless minicpbp.combo.carryWeights=true
					double switchFrac = Double.parseDouble(System.getProperty("minicpbp.combo.switchFrac", "0"));
					// minicpbp.combo.failBudgetPerVar=c: phase 1 also ends after c x (number of decision variables)
					// failures (a deterministic cost budget, scaled like the restart cutoffs)
					double failPerVar = Double.parseDouble(System.getProperty("minicpbp.combo.failBudgetPerVar", "0"));
					long failBudget = failPerVar > 0 ? (long) (failPerVar * decisionsVars.length) : Long.MAX_VALUE;
					// minicpbp.combo.phase1Props=N: before the configured search, min + plain DFS with BP off for N
					// propagator executions (three-phase schedule); minicpbp.combo.bpWork=W: the configured search also
					// ends after W work units (propagations + BP factor updates) of its own. Both deterministic.
					long bpWork = Long.getLong("minicpbp.combo.bpWork", 0L);
					boolean combo = switchFrac > 0 || failPerVar > 0 || phase1Props > 0 || bpWork > 0
							|| Integer.getInteger("minicpbp.lds.maxPassBudget", 0) > 0;
					Procedure onSol2 = () -> {
						foundSolution.set(true);
						solutionStrs.add(0, frontend.getSolutionStr(extractSolutionStr));
					};
					stats = null;
					if (combo && phase1Props > 0) {
						Solver.PropaMode mode0 = minicp.getMode();
						minicp.setMode(Solver.PropaMode.SP);
						Search phase1 = null;
						try {
							phase1 = makeDfs(minicp, phased(decisionsVars, vs -> domWdeg(vs)));
						} catch (InconsistencyException ignored) {
							// Do we consider this a pre init fail?
							earlyReturnSummary.run();
							return;
						}

						phase1.onSolution(onSol2);
						long p0 = minicpbp.engine.core.MiniCP.propagations;
						stats = phase1.solve(limit.or(ss -> minicpbp.engine.core.MiniCP.propagations - p0 >= phase1Props));
						System.err.println("c combo: phase 1 (min DFS) " + stats.numberOfNodes() + " nodes, "
								+ (minicpbp.engine.core.MiniCP.propagations - p0) + " propagations, "
								+ (System.currentTimeMillis() - t0) + " ms" + (foundSolution.get() || stats.isCompleted() ? ", decided" : ""));
						if (!foundSolution.get() && !stats.isCompleted()) {
							minicp.setMode(mode0);
							// minicpbp.combo.carryWeights1=true keeps phase 1's dom/wdeg weights for the BP phase
							Iterator<minicpbp.engine.core.Constraint> it0 = minicp.getConstraints().iterator();
							while (!Boolean.getBoolean("minicpbp.combo.carryWeights1") && it0.hasNext()) {
								minicpbp.engine.core.Constraint c = it0.next();
								if (c instanceof minicpbp.engine.core.AbstractConstraint)
									((minicpbp.engine.core.AbstractConstraint) c).resetFailureCount();
							}

							try {
								search = searchSupplier.get();
							} catch (InconsistencyException ignored) {
								// Do we consider this a pre init fail?
								earlyReturnSummary.run();
								return;
							}
						}
					}
					if (stats != null && (foundSolution.get() || stats.isCompleted() || limit.test(stats))) {
						// decided (or out of time) in phase 1
					} else if (!combo) {
						stats = search.solve(limit);
					} else {
						long switchAt = t0 + (long) ((switchFrac > 0 ? switchFrac : 1.0) * timeout * 1000L);
						final minicpbp.search.Deadline switchUp = new minicpbp.search.Deadline(switchAt);
						long w0 = minicpbp.engine.core.MiniCP.propagations + minicpbp.util.BPStats.factorUpdates;
						long work = bpWork > 0 ? bpWork : Long.MAX_VALUE;
                        assert search != null;
                        stats = search.solve(limit.or(ss -> switchUp.passed() || ss.numberOfFailures() > failBudget
								|| minicpbp.engine.core.MiniCP.propagations + minicpbp.util.BPStats.factorUpdates - w0 >= work));
						switchUp.cancel();
						long tSwitch = System.currentTimeMillis() - t0;
						// -Dminicpbp.debug.lateWeights=true (measurement runs only): at the end of the BP phase, print the
						// concentration of dom/wdeg's failure counts and stop, skipping the later phases
						if (Boolean.getBoolean("minicpbp.debug.lateWeights")) {
							double[] w = minicpbp.util.TieStats.weightSummary(minicp);
							boolean dec = foundSolution.get() || stats.isCompleted();
							System.err.printf(java.util.Locale.ROOT, "c lateWeights decided=%d phase2Nodes=%d failures=%.0f failedShare=%.4f top10Share=%.4f failEntropy=%.4f%n",
									dec ? 1 : 0, stats.numberOfNodes(), w[0], w[1], w[2], w[3]);
							break;
						}
						// minicpbp.combo.mneWork=W (phase 2b, RESEARCH_PLAN.md "Min-entropy comparison"): before the
						// exhaustive phase, min entropy under the same search (LDS, same pass budget) from scratch, BP on,
						// for W work units (propagations + BP factor updates): a blind try at min entropy's niche
						long mneWork = Long.getLong("minicpbp.combo.mneWork", 0L);
						if (mneWork > 0 && !foundSolution.get() && !stats.isCompleted() && !limit.test(stats)) {
							long w2 = minicpbp.engine.core.MiniCP.propagations + minicpbp.util.BPStats.factorUpdates;
							Search phase2b = makeSearch(phased(decisionsVars, vs -> minEntropy(vs)));
							phase2b.onSolution(onSol2);
							SearchStatistics s2b = phase2b.solve(limit.or(ss ->
									minicpbp.engine.core.MiniCP.propagations + minicpbp.util.BPStats.factorUpdates - w2 >= mneWork));
							boolean decided2b = foundSolution.get() || s2b.isCompleted();
							System.err.println("c combo: phase 2b (min entropy) " + s2b.numberOfNodes() + " nodes, "
									+ (System.currentTimeMillis() - t0) + " ms" + (decided2b ? ", decided" : ""));
							if (decided2b || limit.test(s2b)) stats = s2b;
						}
						if (!foundSolution.get() && !stats.isCompleted() && !limit.test(stats)) {
							minicp.setMode(Solver.PropaMode.SP);
							if (!Boolean.getBoolean("minicpbp.combo.carryWeights")) {
								Iterator<minicpbp.engine.core.Constraint> it = minicp.getConstraints().iterator();
								while (it.hasNext()) {
									minicpbp.engine.core.Constraint c = it.next();
									if (c instanceof minicpbp.engine.core.AbstractConstraint)
										((minicpbp.engine.core.AbstractConstraint) c).resetFailureCount();
								}
							}
							Search phase2 = makeDfs(minicp, phased(decisionsVars, vs -> domWdeg(vs)));
							phase2.onSolution(onSol2);
							int n1 = stats.numberOfNodes(), f1 = stats.numberOfFailures();
							stats = phase2.solve(limit);
							System.err.println("c combo: switched at " + tSwitch + " ms after " + n1 + " nodes / " + f1
									+ " failures; phase 2 " + stats.numberOfNodes() + " nodes");
						}
					}
				}
				//find a solution that satisfies all constraints with restarts during the search
				else {
					stats = search.solveRestarts(limit, nbFailCutoff, restartFactor);
				}
				break;
		}
		Long runtime = System.currentTimeMillis() - t0;
		timeUp.cancel();

		// Print result

		if (foundSolution.get() && (!enumerateSolutions || stats.isCompleted())) {
			if (enumerateSolutions) {
				frontend.onAllSolutionsFound(stats, solutionStrs);
			} else {
				frontend.onSolutionFound(stats, solutionStrs.get(0));
			}

			if (checkSolution) {
				for (int i = 0; i < solutionStrs.size(); i++) {
					if (solutionStrs.size() > 1) {
						System.out.println("verifying solution " + (i + 1));
					}
					frontend.verifySolution(solutionStrs.get(i));
				}
			}

			if (enumerateSolutions) {
				System.out.println("printing true marginals of " + solutionStrs.size() + " solutions");
				System.out.println(trueMarginals);
			}

			printSolutions(solutionStrs);
		} else if (stats.isCompleted()) {
			frontend.onNoSolutionFound(stats);
		} else {
			frontend.onInconclusiveSearch(stats);
		}

		// 2026-08-19 LDS amendment: report the exact discrepancy of the
		// solution path (-1 for DFS or when no solution was found).
		int solutionDiscrepancy = (search instanceof LDSearch)
				? ((LDSearch) search).solutionDiscrepancy() : -1;
		// 2026-08-19 run-length accounting (TODO.md item 3): naive LDS
		// re-expands the tree prefix each pass, so cumulative nodes are
		// not comparable to a DFS tree size. Per-pass deltas
		// (cap:nodes:failures:solutions) make total-expanded vs
		// final-pass work distinguishable downstream.
		String ldsPasses = (search instanceof LDSearch)
				? ((LDSearch) search).passSummary() : "";
		frontend.printStats(stats, statsFileStr, runtime, solutionDiscrepancy, ldsPasses);
	}

	public void solve() {
		ModelFormatFrontend frontend;
		try {
			String extension = inputStr.substring(inputStr.lastIndexOf('.')+1);
			if(extension.equals("fzn")) {
				// no banner line: stdout is parsed by MiniZinc's solns2out
				FZN fzn = new FZN(minicp, inputStr);
				// %%%mzn-stat lines only on request (MiniZinc's -s)
				fzn.printStats(Boolean.getBoolean("minicpbp.fzn.stats"));
				frontend = fzn;
			}
			else {
				Log.info(extension);
				System.out.println("XCSP");
				frontend = new XCSP(minicp, inputStr);
			}
		} catch (Exception e) {
			e.printStackTrace();
			return;
		}

		solve(frontend);
	}

	/**
	 * Amendment 10b (probe N phase 2): run an in-process dovetail over LDS
	 * passes on the parsed model, instead of one JVM per pass. The model is
	 * parsed and built once; {@link DovetailSearch} owns the pass schedule, the
	 * per-pass configuration and the completion rule.
	 *
	 * Only the two min-entropy heuristics are accepted: the arms of this
	 * experiment differ in BP configuration and in RNG seed, not in heuristic
	 * family, and the heuristics that also flip the propagation mode (FFRV,
	 * IBS, WDEG) have no meaning inside a BP dovetail.
	 */
	public DovetailSearch.Result solveDovetail(ModelFormatFrontend frontend,
											   BranchingHeuristic heuristic,
											   java.util.List<DovetailSearch.Arm> arms,
											   int[] ladder, long globalBudgetMs,
											   long calibBudgetMs, int maxPasses,
											   String solFileStr) {
		if (heuristic != BranchingHeuristic.MNE && heuristic != BranchingHeuristic.MNERTB)
			throw new IllegalArgumentException("c solveDovetail supports min-entropy and "
					+ "min-entropy-rtb only, not " + heuristic);
		if (frontend.hasFailed()) {
			DovetailSearch.Result r = new DovetailSearch.Result();
			r.status = "UNSAT";
			r.decidingLabel = "root";
			return r;
		}
		minicp.setTraceBPFlag(traceBP);
		minicp.setTraceSearchFlag(traceSearch);
		minicp.setTraceEntropyFlag(traceEntropy);

		IntVar[] vars = frontend.getDecisionVars();
		if (vars.length == 0) {
			DovetailSearch.Result r = new DovetailSearch.Result();
			r.status = "UNSUPPORTED";
			return r;
		}

		boolean extractSolutionStr = true;
		AtomicBoolean foundSolution = new AtomicBoolean(false);
		List<String> solutionStrs = new ArrayList<>();
		SolutionDistribution trueMarginals = new SolutionDistribution();

		// A fresh search AND a fresh branching per pass: minEntropyRandomTieBreak
		// captures the RNG and the branching flags at construction, so a reseed
		// between passes is only visible to a heuristic built after it.
		java.util.function.Supplier<LDSearch> factory = () -> {
			Supplier<Procedure[]> branching = (heuristic == BranchingHeuristic.MNERTB)
					? minEntropyRandomTieBreak(vars) : minEntropy(vars);
			LDSearch s = makeLds(minicp, branching);
			s.onSolution(() -> {
				foundSolution.set(true);
				String solutionStr = frontend.getSolutionStr(extractSolutionStr);
				if (enumerateSolutions) {
					solutionStrs.add(solutionStr);
					trueMarginals.addSolution(vars);
				} else {
					// No need to keep other solutions, only keep latest
					solutionStrs.add(0, solutionStr);
				}
			});
			return s;
		};

		DovetailSearch.Result r = DovetailSearch.run(minicp, factory,
				foundSolution::get, arms, ladder, globalBudgetMs, calibBudgetMs, maxPasses);
		if (foundSolution.get() && solFileStr != null && !solFileStr.isEmpty())
			printSolutions(solutionStrs);
		return r;
	}

	public void parseCli(String[] args) {
		String quotedValidBranchings = branchingMap.keySet().stream().sorted().map(x -> "\"" + x + "\"")
				.collect(Collectors.joining(",\n"));

		String quotedValidSearchTypes = searchTypeMap.keySet().stream().sorted().map(x -> "\"" + x + "\"")
				.collect(Collectors.joining(",\n"));

		Option xcspFileOpt = Option.builder().longOpt("input").argName("FILE").required().hasArg()
				.desc("input FZN or XCSP file").build();

		Option branchingOpt = Option.builder().longOpt("branching").argName("STRATEGY").required().hasArg()
				.desc("branching strategy.\nValid branching strategies are:\n" + quotedValidBranchings).build();

		Option searchOpt = Option.builder().longOpt("search-type").argName("SEARCH").required().hasArg()
				.desc("search type.\nValid search types are:\n" + quotedValidSearchTypes).build();

		Option timeoutOpt = Option.builder().longOpt("timeout").argName("SECONDS").required().hasArg()
				.desc("timeout in seconds").build();

		Option statsFileOpt = Option.builder().longOpt("stats").argName("FILE").hasArg()
				.desc("file for storing the statistics").build();

		Option solFileOpt = Option.builder().longOpt("solution").argName("FILE").hasArg()
				.desc("file for storing the solution").build();

		Option maxIterOpt = Option.builder().longOpt("max-iter").argName("ITERATIONS").hasArg()
				.desc("maximum number of belief propagation iterations").build();

		Option dFactorOpt = Option.builder().longOpt("damping-factor").argName("LAMBDA").hasArg()
				.desc("the damping factor used for damping the messages").build();

		Option checkOpt = Option.builder().longOpt("verify").hasArg(false)
				.desc("check the correctness of obtained solution").build();

		Option dampOpt = Option.builder().longOpt("damp-messages").hasArg(false).desc("damp messages").build();

		Option traceBPOpt = Option.builder().longOpt("trace-bp").hasArg(false)
				.desc("trace the belief propagation progress").build();

		Option traceSearchOpt = Option.builder().longOpt("trace-search").hasArg(false).desc("trace the search progress")
				.build();

		Option restartSearchOpt = Option.builder().longOpt("restart").hasArg(false).desc("authorized restart during search (available with dfs only)")
				.build();
		Option nbFailsCutoffOpt = Option.builder().longOpt("cutoff").argName("CUTOF").hasArg()
				.desc("number of failure before restart").build();
		Option scaleCutoffOpt = Option.builder().longOpt("scale-cutoff").hasArg(false)
				.desc("whether to scale the cutoff with the number of branching variables (default to true)").build();

		Option restartFactorOpt = Option.builder().longOpt("restart-factor").argName("restartFactor").hasArg()
				.desc("factor to increase number of failure before restart").build();

		Option variationThresholdOpt = Option.builder().longOpt("var-threshold").argName("variationThreshold").hasArg()
				.desc("threshold on entropy's variation under to stop belief propagation").build();

		Option initImpactOpt = Option.builder().longOpt("init-impact").hasArg(false).desc("initialize impact before search")
				.build();

		Option dynamicStopBPOpt = Option.builder().longOpt("dynamic-stop").hasArg(false).desc("BP iterations are stopped dynamically instead of a fixed number of iteration")
				.build();

		Option traceNbIterOpt = Option.builder().longOpt("trace-iter").hasArg(false).desc("trace the number of BP iterations before each branching")
				.build();

		Option traceEntropyOpt = Option.builder().longOpt("trace-entropy").hasArg(false).desc("trace the evolution of model's entropy after each BP iteration")
				.build();

		Option enumerateSolutionsOpt = Option.builder().longOpt("enumerate-solutions").hasArg(false).desc("search for all solutions and print true marginals (only for CSPs)")
				.build();

		Options options = new Options();
		options.addOption(xcspFileOpt);
		options.addOption(branchingOpt);
		options.addOption(searchOpt);
		options.addOption(timeoutOpt);
		options.addOption(statsFileOpt);
		options.addOption(solFileOpt);
		options.addOption(maxIterOpt);
		options.addOption(checkOpt);
		options.addOption(traceBPOpt);
		options.addOption(traceSearchOpt);
		options.addOption(dampOpt);
		options.addOption(dFactorOpt);
		options.addOption(restartSearchOpt);
		options.addOption(nbFailsCutoffOpt);
		options.addOption(scaleCutoffOpt);
		options.addOption(restartFactorOpt);
		options.addOption(variationThresholdOpt);
		options.addOption(initImpactOpt);
		options.addOption(dynamicStopBPOpt);
		options.addOption(traceNbIterOpt);
		options.addOption(traceEntropyOpt);
		options.addOption(enumerateSolutionsOpt);

		CommandLineParser parser = new DefaultParser();
		CommandLine cmd = null;
		try {
			cmd = parser.parse(options, args);
		} catch (ParseException exp) {
			Log.error(exp.getMessage());
			new HelpFormatter().printHelp("solve-XCSP", options);
			System.exit(1);
		}

		String branchingStr = cmd.getOptionValue("branching");
		checkBranchingOption(branchingStr);
		heuristic = branchingMap.get(branchingStr);

		String searchTypeStr = cmd.getOptionValue("search-type");
		checkSearchTypeOption(searchTypeStr);
		searchType = searchTypeMap.get(searchTypeStr);


		inputStr = cmd.getOptionValue("input");
		checkInputOption(inputStr);

		String timeoutStr = cmd.getOptionValue("timeout");
		timeout = checkTimeoutOption(timeoutStr);

		if (cmd.hasOption("stats")) {
			statsFileStr = cmd.getOptionValue("stats");
			checkCreateFile(statsFileStr);
		}

		if (cmd.hasOption("solution")) {
			solFileStr = cmd.getOptionValue("solution");
			checkCreateFile(solFileStr);
		}

		if (cmd.hasOption("max-iter"))
			maxIter = Integer.parseInt(cmd.getOptionValue("max-iter"));

		if (cmd.hasOption("damping-factor"))
			dampingFactor = Double.parseDouble(cmd.getOptionValue("damping-factor"));

		if(cmd.hasOption("cutoff"))
			nbFailCutoff = Integer.parseInt(cmd.getOptionValue("cutoff"));

		if(cmd.hasOption("restart-factor"))
			restartFactor = Double.parseDouble(cmd.getOptionValue("restart-factor"));

		if(cmd.hasOption("var-threshold"))
			variationThreshold = Double.parseDouble(cmd.getOptionValue("var-threshold"));

		checkSolution = (cmd.hasOption("verify"));
		damp = (cmd.hasOption("damp-messages"));
		restart = (cmd.hasOption("restart"));
		initImpact = (cmd.hasOption("init-impact"));
		dynamicStopBP = (cmd.hasOption("dynamic-stop"));
		enumerateSolutions = (cmd.hasOption("enumerate-solutions"));
		scaleCutoff = cmd.hasOption("scale-cutoff");

		traceBP = (cmd.hasOption("trace-bp"));
		traceSearch = (cmd.hasOption("trace-search"));
		traceNbIter = (cmd.hasOption("trace-iter"));
		traceEntropy = (cmd.hasOption("trace-entropy"));
	}

	public static void main(String[] args) {
		SolveXCSPFZN app = new SolveXCSPFZN();
		app.parseCli(args);
		app.solve();
	}

	public Solver getSolver() {
		return minicp;
	}

	public void setTraceBP(boolean traceBP) {
		this.traceBP = traceBP;
	}
	public void setTraceSearch(boolean traceSearch) {
		this.traceSearch = traceSearch;
	}
	public void setTraceEntropy(boolean traceEntropy) {
		this.traceEntropy = traceEntropy;
	}
	public void setInputStr(String inputStr) {
		this.inputStr = inputStr;
	}
	public void setHeuristic(BranchingHeuristic heuristic) {
		this.heuristic = heuristic;
	}
	public void setTimeout(int timeout) {
		this.timeout = timeout;
	}
	public void setSearchType(TreeSearchType searchType) {
		this.searchType = searchType;
	}
	public void setCheckSolution(boolean checkSolution) {
		this.checkSolution = checkSolution;
	}
	public void setStatsFileStr(String statsFileStr) {
		this.statsFileStr = statsFileStr;
	}
	public void setSolFileStr(String solFileStr) {
		this.solFileStr = solFileStr;
	}
	public void setMaxIter(int maxIter) {
		this.maxIter = maxIter;
	}
	public void setRestart(boolean restart) {
		this.restart = restart;
	}
	public void setNbFailCutoff(int nbFailCutoff) {
		this.nbFailCutoff = nbFailCutoff;
	}
	public void setRestartFactor(double restartFactor) {
		this.restartFactor = restartFactor;
	}
	public void setInitImpact(boolean initImpact) {
		this.initImpact = initImpact;
	}
	public void setEnumerateSolutions(boolean enumerateSolutions) {
		this.enumerateSolutions = enumerateSolutions;
	}

	/**
	 * Creates a search (either DFS or LDS) with a given branching heuristic
	 * @param branching a branching heuristic
	 * @return a search object
	 */
	/**
	 * Branches on the frontend's priority variables first, then on all
	 * decision variables; just the latter when there are no priority variables.
	 */
	private Supplier<Procedure[]> phased(IntVar[] all, java.util.function.Function<IntVar[], Supplier<Procedure[]>> heuristic) {
		if (priorityVars.length == 0)
			return heuristic.apply(all);
		return and(heuristic.apply(priorityVars), heuristic.apply(all));
	}

	private Search makeSearch(Supplier<Procedure[]> branching) {
		Search search = null;
		switch (searchType) {
			case DFS:
				search = makeDfs(minicp, branching);
				break;
			case LDS:
				search = makeLds(minicp, branching);
				break;
			default:
				System.out.println("unknown search type");
				System.exit(1);
		}
		return search;
	}

	private void printSolutions(List<String> solutionStrs) {
		if (!Objects.equals(solFileStr, "")) {
			try {
				PrintWriter out = new PrintWriter(new File(solFileStr));
				for (String solutionStr : solutionStrs) {
					out.print(solutionStr);
				}
				out.close();
			} catch (FileNotFoundException e) {
				e.printStackTrace();
				System.out.println("unable to create file " + solFileStr);
				System.exit(1);
			}
		}

	}

	private static void checkBranchingOption(String branchingStr) {

		if (!branchingMap.containsKey(branchingStr)) {
			Log.info("invalid branching strategy " + branchingStr);
			Log.info("Branching strategy should be one of the following: ");
			for (String branching : branchingMap.keySet())
				Log.info(branching);
			System.exit(1);
		}
	}

	private static void checkSearchTypeOption(String searchTypeStr) {

		if (!searchTypeMap.containsKey(searchTypeStr)) {
			Log.info("invalid search type " + searchTypeStr);
			Log.info("Search type should be one of the following: ");
			for (String branching : searchTypeMap.keySet())
				Log.info(branching);
			System.exit(1);
		}
	}

	private static void checkInputOption(String inputStr) {
		File inputFile = new File(inputStr);
		if (!inputFile.exists()) {
			Log.info("input file " + inputStr + " does not exist!");
			System.exit(1);
		}
	}

	private static int checkTimeoutOption(String timeoutStr) {
		Integer timeout = null;
		try {
			timeout = Integer.valueOf(timeoutStr);
		} catch (NumberFormatException e) {
			e.printStackTrace();
			Log.info("invalid timeout string " + timeoutStr);
			System.exit(1);
		}

		if (timeout < 0 || timeout > Integer.MAX_VALUE) {
			Log.info("invalid timeout " + timeout);
			System.exit(1);
		}

		return timeout.intValue();
	}

	private static void checkCreateFile(String filename) {
		File f = new File(filename);
		if (f.exists())
			f.delete();
		try {
			if (!f.createNewFile()) {
				Log.info("can not create file " + filename);
				System.exit(1);
			}
		} catch (Exception e) {
			e.printStackTrace();
			Log.info("can not create file " + filename);
			System.exit(1);
		}
	}
}

