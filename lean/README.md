# lean/ : vendored Lean package (subset of CWFlow)

The hair-clip Lean work lives in `CWFlow/Curve/` (CDF well-posedness, L² criterion, endgame) and
`CWFlow/Hairclip/` plus `CWFlow/HairclipGlue/` (step-3 formalisation, in progress). These import
a large part of the general CWFlow library, so the vendored set is the transitive import closure
of the five root modules below: **736 files, 158904 lines**. The CWFlow files outside the
closure (`AK/`, `Weinstein/Radial.lean`, `Weinstein/Intrinsic.lean` and a few others) are not included.

**What is proved, what it assumes, and what is not yet formalised: see `../STATUS.md`.**

## Source
- Repository: the author's local CWFlow repo (no public remote), commit
  `ac254853e1e315591dcf60d519f283a6a6f16e83` (Nov 29, 2026; aggregator `CWFlow.Hairclip.All6`).
  The files were taken with `git archive`/`git cat-file` at that commit, so the bytes are exactly those of the
  commit; the sha256 of every vendored file was checked against its blob
  (`s1spec/writeup/review_pack/tools/check_sha.py`).
- The previous snapshot of this directory (Nov 24) was the closure of `CWFlow.Curve.All` at commit 3130aef;
  all 184 of those files are unchanged at ac25485.
- Roots: `CWFlow.Curve.All`, `CWFlow.Curve.EndgameAll`, `CWFlow.Hairclip.All6`, `CWFlow.HairclipGlue.OfFlow`,
  `CWFlow.HairclipGlue.SymInst`. The closure (only `CWFlow.*` imports followed) was checked to be closed, with no
  stray files and all external imports resolving in Mathlib, DifferentialGeometry or ShortTime
  (`s1spec/writeup/review_pack/tools/check_closed.py`).

## Dependencies (not vendored)
- `ShortTime`: the author's package `parabolic-short-time-lean`. The original lakefile uses a
  local path (`../MM`); `lakefile.toml` here requires it from git at commit
  `7b15b01b2d957ffa977396b3d555ad37b27cb515`. That commit was the clean HEAD of `../MM`, and it is on
  `origin/main`. That GitHub repository is public. It pins
  DifferentialGeometry v0.1.3 (qinz1yang/differential-geometry) and Mathlib v4.33.1.
- Toolchain: `leanprover/lean4:v4.33.1` (`lean-toolchain`).
- `lake-manifest.json` pins `ShortTime` at `7b15b01b2d957ffa977396b3d555ad37b27cb515` together with exact commits for `DifferentialGeometry`, `mathlib`, and all transitive dependencies. Do **not** run `lake update` (which would float transitive `"main"`/`"master"` dependencies); `lake exe cache get` or `lake build` will materialize `.lake/packages` at the pinned commits. (`lakefile.orig.toml` and `lake-manifest.orig.json` are kept for provenance only.)
- The library roots (`roots` in `lakefile.toml`) are `CWFlow.Curve.All`, `CWFlow.Curve.EndgameAll`,
  `CWFlow.Hairclip.All6`, `CWFlow.HairclipGlue.OfFlow` and `CWFlow.HairclipGlue.SymInst`, with `globs = ["CWFlow.+"]` so Lake registers all vendored `CWFlow.*` submodules. The original `CWFlow.lean`
  (which imports the whole library) is not vendored.

## Status
- **This vendored copy was NOT built here.** In the original repository the same files built with
  `lake build CWFlow.Hairclip.All6` (3343 jobs, 0 errors, 0 `sorryAx`), `lake build CWFlow.HairclipGlue.SymInst`,
  `lake build CWFlow.HairclipGlue.OfFlow` and `lake build CWFlow.Curve.All` / `CWFlow.Curve.EndgameAll`; build logs are under
  `s1spec/writeup/lean_wp/HOUSEKEEPING*/`, `s1spec/writeup/lean_m1/` and `s1spec/writeup/lean_bridge/`.
- Axiom checks are in the sources as `#guard_msgs` blocks expecting `[propext, Classical.choice, Quot.sound]`.
- To build: `lake exe cache get && LEAN_NUM_THREADS=1 lake build CWFlow.Hairclip.All6` (see `../STATUS.md` for memory notes).

## Main results (CWFlow/Curve)
T1 `cdf_exists_maximal` (maximal CDF flow; if T_max < ∞ then ∫κ² ds is unbounded); T2 `cdf_extends_of_bounded_energy`;
T3 `aNormSq_eq_curv_sq`; T4 `IsFlow.lift_isCDF`; T5 `IsCDF.curv_sq_le`; `exists_isLagImmersion_of_periodic`,
`cdf_maximal_shift`, `isFlow_glue_endpoint`; n=1 port `cdf_exists`, `cdf_unique`, `cdf_unique_up_to_reparam`,
`cdf_symmetric`, `flowVel_eq_neg_kss` (N1.lean). See `s1spec/writeup/lean_bridge/REVIEW_W7.md`.

## Closure by directory
| Directory | Files | Lines |
|---|---:|---:|
| CWFlow/Bridge/ | 11 | 2332 |
| CWFlow/Curve/ | 20 | 4082 |
| CWFlow/Extension/ | 76 | 23517 |
| CWFlow/Flow/ | 30 | 5247 |
| CWFlow/Hairclip/ (top level) | 56 | 8913 |
| CWFlow/Hairclip/Cells/ | 15 | 2810 |
| CWFlow/Hairclip/Chart/ | 3 | 718 |
| CWFlow/Hairclip/E02S/ | 45 | 8566 |
| CWFlow/Hairclip/EI/ | 36 | 6124 |
| CWFlow/Hairclip/EI2/ | 16 | 3702 |
| CWFlow/Hairclip/EIS/ | 12 | 2157 |
| CWFlow/Hairclip/Gauge/ | 9 | 1171 |
| CWFlow/Hairclip/H6/ | 5 | 1041 |
| CWFlow/Hairclip/K6/ | 17 | 1692 |
| CWFlow/Hairclip/LemmaO/ | 28 | 4980 |
| CWFlow/Hairclip/Lift/ | 4 | 1199 |
| CWFlow/Hairclip/ModM/ | 64 | 22412 |
| CWFlow/Hairclip/P3/ | 23 | 3744 |
| CWFlow/Hairclip/SA/ | 6 | 979 |
| CWFlow/Hairclip/SAD1/ | 141 | 32571 |
| CWFlow/Hairclip/SAProof/ | 11 | 1163 |
| CWFlow/Hairclip/Toolkit/ | 6 | 985 |
| CWFlow/Hairclip/Toolkit2/ | 6 | 849 |
| CWFlow/Hairclip/U1/ | 5 | 617 |
| CWFlow/Hairclip/U1P/ | 38 | 6797 |
| CWFlow/HairclipGlue/ | 2 | 145 |
| CWFlow/Interp/ | 19 | 5424 |
| CWFlow/Moser/ | 7 | 1300 |
| CWFlow/Scalar/ | 15 | 2281 |
| CWFlow/Weinstein/ | 10 | 1386 |
| **total** | **736** | **158904** |

## Full file list (lines, path)
```
   404  CWFlow/Bridge/ChartJet.lean
   291  CWFlow/Bridge/Contract.lean
    52  CWFlow/Bridge/Data.lean
   168  CWFlow/Bridge/Defs.lean
   104  CWFlow/Bridge/Existence.lean
   163  CWFlow/Bridge/Fields.lean
   172  CWFlow/Bridge/GraphChart.lean
   375  CWFlow/Bridge/Realizable.lean
    91  CWFlow/Bridge/ScalarSolution.lean
   131  CWFlow/Bridge/ScalarTensor.lean
   381  CWFlow/Bridge/Smooth.lean
    19  CWFlow/Curve/All.lean
   502  CWFlow/Curve/Arclength.lean
   222  CWFlow/Curve/CircleChart.lean
   120  CWFlow/Curve/Criterion.lean
    41  CWFlow/Curve/Defs.lean
   523  CWFlow/Curve/Endgame.lean
     9  CWFlow/Curve/EndgameAll.lean
   421  CWFlow/Curve/EndgameScale.lean
    87  CWFlow/Curve/EndgameTurn.lean
   384  CWFlow/Curve/Energy.lean
    41  CWFlow/Curve/Lift.lean
    88  CWFlow/Curve/Lift3.lean
   104  CWFlow/Curve/LiftA.lean
    54  CWFlow/Curve/LiftC.lean
    76  CWFlow/Curve/LiftV.lean
   171  CWFlow/Curve/MaxShift.lean
   341  CWFlow/Curve/N1.lean
   387  CWFlow/Curve/N1Basic.lean
   347  CWFlow/Curve/Periodic.lean
   145  CWFlow/Curve/Periodic2Circle.lean
   240  CWFlow/Extension/ChartAbsorb.lean
   249  CWFlow/Extension/ChartBounds.lean
   548  CWFlow/Extension/ChartDeriv.lean
   244  CWFlow/Extension/ChartEnergy.lean
   432  CWFlow/Extension/ChartGraphEvol.lean
   115  CWFlow/Extension/ChartSup.lean
   258  CWFlow/Extension/CovSymbols.lean
   465  CWFlow/Extension/Cover.lean
   158  CWFlow/Extension/EnergyBound.lean
   331  CWFlow/Extension/EnergyCompare.lean
   182  CWFlow/Extension/EnergySymbol.lean
   476  CWFlow/Extension/EvolPointwise.lean
   134  CWFlow/Extension/EvolWeights.lean
   264  CWFlow/Extension/FlowBridge.lean
   168  CWFlow/Extension/FlowClosed.lean
    41  CWFlow/Extension/FlowM.lean
   297  CWFlow/Extension/GNorm.lean
   219  CWFlow/Extension/GaugeTerm.lean
   440  CWFlow/Extension/GlobalIneq.lean
    83  CWFlow/Extension/GlobalSetup.lean
   170  CWFlow/Extension/GraphAt.lean
   364  CWFlow/Extension/GraphBridge.lean
    56  CWFlow/Extension/GraphChart.lean
   291  CWFlow/Extension/GraphCoeff.lean
   234  CWFlow/Extension/GraphLocal.lean
   417  CWFlow/Extension/GraphPiece.lean
   329  CWFlow/Extension/GraphRadius.lean
   348  CWFlow/Extension/GraphRadiusLift.lean
   349  CWFlow/Extension/GraphRadiusLocal.lean
   534  CWFlow/Extension/GraphTower.lean
   498  CWFlow/Extension/IBPBounds.lean
   128  CWFlow/Extension/ImmCoord.lean
   460  CWFlow/Extension/ImmDiv.lean
   261  CWFlow/Extension/ImmPot.lean
   455  CWFlow/Extension/ImmReparam.lean
   270  CWFlow/Extension/ImmSmooth.lean
   543  CWFlow/Extension/IntM.lean
   102  CWFlow/Extension/JetIBP.lean
   321  CWFlow/Extension/JetOfSymbol.lean
   157  CWFlow/Extension/JetSymm.lean
   192  CWFlow/Extension/JetTime.lean
   680  CWFlow/Extension/LeadingLower.lean
   703  CWFlow/Extension/LeadingMain.lean
   172  CWFlow/Extension/LimitChart.lean
   523  CWFlow/Extension/LimitChartAux.lean
   236  CWFlow/Extension/LimitM.lean
   213  CWFlow/Extension/LimitMAux.lean
   180  CWFlow/Extension/LimitScaled.lean
   170  CWFlow/Extension/LimitT.lean
   347  CWFlow/Extension/LocalEvolution.lean
   122  CWFlow/Extension/LocalWeight.lean
   850  CWFlow/Extension/Partition.lean
   455  CWFlow/Extension/Persist.lean
   386  CWFlow/Extension/PieceFlow.lean
   227  CWFlow/Extension/PotReparam.lean
   366  CWFlow/Extension/PullZ.lean
   252  CWFlow/Extension/Rescale.lean
   184  CWFlow/Extension/SliceSmooth.lean
   458  CWFlow/Extension/Slope.lean
   203  CWFlow/Extension/SymbolDeriv.lean
   172  CWFlow/Extension/SymbolLow.lean
   378  CWFlow/Extension/SymbolProd.lean
    60  CWFlow/Extension/SymbolTime.lean
   234  CWFlow/Extension/SymbolTotalD.lean
   493  CWFlow/Extension/Symbols.lean
   183  CWFlow/Extension/TensorOps.lean
   186  CWFlow/Extension/TimeGraph.lean
   527  CWFlow/Extension/TimeGraphFlow.lean
   242  CWFlow/Extension/TimeGraphUnif.lean
   465  CWFlow/Extension/VelBound.lean
   304  CWFlow/Extension/VolChart.lean
   498  CWFlow/Extension/VolEvol.lean
   367  CWFlow/Extension/VolM.lean
   258  CWFlow/Extension/WeightIntegral.lean
   297  CWFlow/Extension/WeightTop.lean
   303  CWFlow/Extension/Weights.lean
   167  CWFlow/Flow/DiffeoChart.lean
    50  CWFlow/Flow/ExtensionTheorem.lean
   240  CWFlow/Flow/FlowExistence.lean
    56  CWFlow/Flow/FlowS.lean
   117  CWFlow/Flow/FlowUnique.lean
   227  CWFlow/Flow/Gauge.lean
   250  CWFlow/Flow/GaugeEvolution.lean
   163  CWFlow/Flow/GaugeGraph.lean
   235  CWFlow/Flow/GaugePotential.lean
   271  CWFlow/Flow/GlobalGauge.lean
   148  CWFlow/Flow/GraphImm.lean
   468  CWFlow/Flow/GraphUnique.lean
   106  CWFlow/Flow/InducedMetric.lean
    94  CWFlow/Flow/JointFamily.lean
    98  CWFlow/Flow/LiftTopology.lean
    53  CWFlow/Flow/LocalInverse.lean
    44  CWFlow/Flow/Main.lean
   117  CWFlow/Flow/MaximalFlow.lean
   323  CWFlow/Flow/NormalFlow.lean
   295  CWFlow/Flow/NormalTransport.lean
   199  CWFlow/Flow/Potential.lean
   122  CWFlow/Flow/Reparam.lean
   315  CWFlow/Flow/Restart.lean
   144  CWFlow/Flow/RestartScalar.lean
   273  CWFlow/Flow/ShortUnique.lean
    89  CWFlow/Flow/TanAlgebra.lean
   160  CWFlow/Flow/TanField.lean
   208  CWFlow/Flow/Tangential.lean
    41  CWFlow/Flow/UniqueMain.lean
   174  CWFlow/Flow/Velocity.lean
    94  CWFlow/Hairclip/All.lean
    89  CWFlow/Hairclip/All2.lean
   111  CWFlow/Hairclip/All3.lean
    89  CWFlow/Hairclip/All4.lean
    43  CWFlow/Hairclip/All5.lean
    12  CWFlow/Hairclip/All6.lean
   330  CWFlow/Hairclip/BSMembers.lean
   147  CWFlow/Hairclip/Bootstrap.lean
   127  CWFlow/Hairclip/BootstrapStatement.lean
    15  CWFlow/Hairclip/Cells/All.lean
   147  CWFlow/Hairclip/Cells/BSBridge.lean
   165  CWFlow/Hairclip/Cells/CellsB1.lean
   123  CWFlow/Hairclip/Cells/Compare.lean
   266  CWFlow/Hairclip/Cells/Defs.lean
    65  CWFlow/Hairclip/Cells/E02SLink.lean
    66  CWFlow/Hairclip/Cells/ExpQ.lean
   256  CWFlow/Hairclip/Cells/MarchStep.lean
   162  CWFlow/Hairclip/Cells/Reflected.lean
   102  CWFlow/Hairclip/Cells/Sanity.lean
   245  CWFlow/Hairclip/Cells/Statement.lean
   603  CWFlow/Hairclip/Cells/Table.lean
    30  CWFlow/Hairclip/Cells/TableCheck.lean
   318  CWFlow/Hairclip/Cells/Tail.lean
   247  CWFlow/Hairclip/Cells/Transfer.lean
   206  CWFlow/Hairclip/Chart/ArcPersist.lean
   257  CWFlow/Hairclip/Chart/ArcStep.lean
   255  CWFlow/Hairclip/Chart/IFT1D.lean
    40  CWFlow/Hairclip/Defs2Check.lean
   223  CWFlow/Hairclip/Defs2Families.lean
   268  CWFlow/Hairclip/Defs2Far.lean
   172  CWFlow/Hairclip/DefsChart.lean
    54  CWFlow/Hairclip/DefsChartLemmas.lean
   320  CWFlow/Hairclip/DefsCutoff.lean
   234  CWFlow/Hairclip/DefsEnergy.lean
    91  CWFlow/Hairclip/DefsWellDefined.lean
    23  CWFlow/Hairclip/E02S/All.lean
    65  CWFlow/Hairclip/E02S/B1c16.lean
   942  CWFlow/Hairclip/E02S/Const.lean
   131  CWFlow/Hairclip/E02S/Defs.lean
   230  CWFlow/Hairclip/E02S/Drho.lean
   386  CWFlow/Hairclip/E02S/E0Comm.lean
    84  CWFlow/Hairclip/E02S/E0CommDefs.lean
    64  CWFlow/Hairclip/E02S/E0TDefs.lean
   305  CWFlow/Hairclip/E02S/E2Comm.lean
   116  CWFlow/Hairclip/E02S/E2D000.lean
    93  CWFlow/Hairclip/E02S/E2Nl1.lean
    98  CWFlow/Hairclip/E02S/E2Nl2.lean
   334  CWFlow/Hairclip/E02S/E2Nl3.lean
   341  CWFlow/Hairclip/E02S/Expr.lean
    68  CWFlow/Hairclip/E02S/Gard.lean
   413  CWFlow/Hairclip/E02S/Gard2.lean
   232  CWFlow/Hairclip/E02S/Hyp.lean
    36  CWFlow/Hairclip/E02S/LamtLink.lean
   243  CWFlow/Hairclip/E02S/LopDeriv.lean
   218  CWFlow/Hairclip/E02S/NlAsm1.lean
   190  CWFlow/Hairclip/E02S/NlAsm2.lean
   153  CWFlow/Hairclip/E02S/NlAsm3.lean
   170  CWFlow/Hairclip/E02S/NlCore.lean
   255  CWFlow/Hairclip/E02S/NlCub.lean
    93  CWFlow/Hairclip/E02S/NlCubData.lean
   211  CWFlow/Hairclip/E02S/NlCurvFun.lean
    83  CWFlow/Hairclip/E02S/NlCurvJet.lean
   169  CWFlow/Hairclip/E02S/NlDrift.lean
   242  CWFlow/Hairclip/E02S/NlHair.lean
    42  CWFlow/Hairclip/E02S/NlIBP.lean
   150  CWFlow/Hairclip/E02S/NlIBPCurv.lean
   192  CWFlow/Hairclip/E02S/NlIdent.lean
   127  CWFlow/Hairclip/E02S/NlJet.lean
   159  CWFlow/Hairclip/E02S/NlLin.lean
   263  CWFlow/Hairclip/E02S/NlLine.lean
   252  CWFlow/Hairclip/E02S/NlStrip.lean
   139  CWFlow/Hairclip/E02S/NlTaylor.lean
   320  CWFlow/Hairclip/E02S/NumE0T.lean
    82  CWFlow/Hairclip/E02S/ProofsA.lean
   115  CWFlow/Hairclip/E02S/ProofsSpec.lean
    47  CWFlow/Hairclip/E02S/ProofsSups.lean
    81  CWFlow/Hairclip/E02S/Sanity.lean
    68  CWFlow/Hairclip/E02S/Spectral.lean
   334  CWFlow/Hairclip/E02S/Split.lean
   207  CWFlow/Hairclip/E02S/Statement.lean
   279  CWFlow/Hairclip/EI/JoinReg.lean
   336  CWFlow/Hairclip/EI/JoinSplit.lean
   242  CWFlow/Hairclip/EI/JoinT123.lean
    34  CWFlow/Hairclip/EI/L0All.lean
   150  CWFlow/Hairclip/EI/L0Coef.lean
    92  CWFlow/Hairclip/EI/L0Common.lean
   106  CWFlow/Hairclip/EI/L0D000.lean
   184  CWFlow/Hairclip/EI/L0Nlow.lean
   156  CWFlow/Hairclip/EI/L0Pair.lean
   250  CWFlow/Hairclip/EI/L0Reg.lean
   117  CWFlow/Hairclip/EI/L0Statement.lean
    40  CWFlow/Hairclip/EI/L0Sum.lean
   196  CWFlow/Hairclip/EI/L0T4.lean
    49  CWFlow/Hairclip/EI/L0T5Common.lean
   132  CWFlow/Hairclip/EI/L0T5IR.lean
    61  CWFlow/Hairclip/EI/L0T5Split.lean
   186  CWFlow/Hairclip/EI/L0T5Z1.lean
   136  CWFlow/Hairclip/EI/L0T6.lean
   168  CWFlow/Hairclip/EI/Level0.lean
   218  CWFlow/Hairclip/EI/ModBoundsA.lean
   178  CWFlow/Hairclip/EI/ModBoundsB.lean
   219  CWFlow/Hairclip/EI/ModCalc.lean
   206  CWFlow/Hairclip/EI/ModCont.lean
   185  CWFlow/Hairclip/EI/ModDecomp.lean
   261  CWFlow/Hairclip/EI/ModLevel0.lean
   120  CWFlow/Hairclip/EI/ModShape.lean
   235  CWFlow/Hairclip/EI/ModT12.lean
   170  CWFlow/Hairclip/EI/ModT7.lean
   137  CWFlow/Hairclip/EI/ModTables.lean
   161  CWFlow/Hairclip/EI/SupsCalc.lean
   103  CWFlow/Hairclip/EI/SupsClose.lean
   189  CWFlow/Hairclip/EI/SupsCut.lean
   217  CWFlow/Hairclip/EI/SupsDerived.lean
   155  CWFlow/Hairclip/EI/SupsInterp.lean
   199  CWFlow/Hairclip/EI/SupsReg.lean
   257  CWFlow/Hairclip/EI/SupsTier3.lean
    34  CWFlow/Hairclip/EI2/All.lean
   218  CWFlow/Hairclip/EI2/Coef9.lean
   234  CWFlow/Hairclip/EI2/Common.lean
    66  CWFlow/Hairclip/EI2/EnergyV2.lean
   348  CWFlow/Hairclip/EI2/HairT138.lean
   363  CWFlow/Hairclip/EI2/IRT246.lean
   166  CWFlow/Hairclip/EI2/JoinL2.lean
   273  CWFlow/Hairclip/EI2/Level2.lean
   374  CWFlow/Hairclip/EI2/ModL2.lean
   263  CWFlow/Hairclip/EI2/ModL2b.lean
   327  CWFlow/Hairclip/EI2/NlowD.lean
    95  CWFlow/Hairclip/EI2/Statement.lean
   164  CWFlow/Hairclip/EI2/T1.lean
   235  CWFlow/Hairclip/EI2/T5IRL2.lean
   282  CWFlow/Hairclip/EI2/T5Prim.lean
   260  CWFlow/Hairclip/EI2/T5Z1L2.lean
   199  CWFlow/Hairclip/EIS/Const.lean
   276  CWFlow/Hairclip/EIS/ConstS.lean
   273  CWFlow/Hairclip/EIS/ConstT.lean
   337  CWFlow/Hairclip/EIS/Defs.lean
    82  CWFlow/Hairclip/EIS/DerivedSups.lean
    90  CWFlow/Hairclip/EIS/EIStatement.lean
   173  CWFlow/Hairclip/EIS/Expr.lean
   119  CWFlow/Hairclip/EIS/Hyp.lean
    80  CWFlow/Hairclip/EIS/KUDerive.lean
   312  CWFlow/Hairclip/EIS/NumT.lean
   158  CWFlow/Hairclip/EIS/NumW.lean
    58  CWFlow/Hairclip/EIS/Print.lean
   435  CWFlow/Hairclip/EndgameCore.lean
   150  CWFlow/Hairclip/EnergyV0.lean
    45  CWFlow/Hairclip/EnergyV0Statement.lean
   271  CWFlow/Hairclip/GSUnique.lean
    37  CWFlow/Hairclip/GSUniqueStatement.lean
    45  CWFlow/Hairclip/Gauge/All.lean
    76  CWFlow/Hairclip/Gauge/Defs.lean
   254  CWFlow/Hairclip/Gauge/Gauge.lean
    63  CWFlow/Hairclip/Gauge/GaugeStatement.lean
   227  CWFlow/Hairclip/Gauge/LocalPDE.lean
   154  CWFlow/Hairclip/Gauge/Persist.lean
    41  CWFlow/Hairclip/Gauge/Reflect.lean
   175  CWFlow/Hairclip/Gauge/Reparam.lean
   136  CWFlow/Hairclip/Gauge/Scale.lean
   117  CWFlow/Hairclip/GraphOpAlgebra.lean
   118  CWFlow/Hairclip/GraphOpAssemble.lean
   224  CWFlow/Hairclip/GraphOpDefs.lean
   174  CWFlow/Hairclip/GraphOpFrenet.lean
   147  CWFlow/Hairclip/GraphOpKss.lean
   311  CWFlow/Hairclip/GraphOpKssStages.lean
    41  CWFlow/Hairclip/GraphOpMain.lean
   170  CWFlow/Hairclip/GraphOpReparam.lean
   109  CWFlow/Hairclip/GraphOpStatement.lean
   233  CWFlow/Hairclip/H6/Arc.lean
   103  CWFlow/Hairclip/H6/Closure.lean
   247  CWFlow/Hairclip/H6/Defs.lean
   268  CWFlow/Hairclip/H6/Numbers.lean
   190  CWFlow/Hairclip/H6/TwoArcs.lean
   231  CWFlow/Hairclip/HandOff.lean
   195  CWFlow/Hairclip/K5Join.lean
   133  CWFlow/Hairclip/K5JoinCalc.lean
   282  CWFlow/Hairclip/K5JoinOpen.lean
   112  CWFlow/Hairclip/K5JoinStatement.lean
   213  CWFlow/Hairclip/K5JoinV2.lean
   128  CWFlow/Hairclip/K5JoinV2Statement.lean
    11  CWFlow/Hairclip/K6/All.lean
   153  CWFlow/Hairclip/K6/CLink.lean
    57  CWFlow/Hairclip/K6/CLinkDefs.lean
   162  CWFlow/Hairclip/K6/EIStatement.lean
   106  CWFlow/Hairclip/K6/HairDefs.lean
   110  CWFlow/Hairclip/K6/HairT13.lean
   184  CWFlow/Hairclip/K6/HairT2.lean
   152  CWFlow/Hairclip/K6/HairWeight.lean
   126  CWFlow/Hairclip/K6/IBP.lean
   141  CWFlow/Hairclip/K6/LemmaD.lean
    44  CWFlow/Hairclip/K6/LemmaDStatement.lean
    93  CWFlow/Hairclip/K6/NumericsK6.lean
    47  CWFlow/Hairclip/K6/NumericsK6C.lean
    50  CWFlow/Hairclip/K6/ShapeLink.lean
   113  CWFlow/Hairclip/K6/T1.lean
    54  CWFlow/Hairclip/K6/T2.lean
    89  CWFlow/Hairclip/K6/T3.lean
   103  CWFlow/Hairclip/LemmaO/All.lean
   128  CWFlow/Hairclip/LemmaO/Annulus.lean
   239  CWFlow/Hairclip/LemmaO/Coef.lean
   183  CWFlow/Hairclip/LemmaO/CutoffEnergy.lean
    74  CWFlow/Hairclip/LemmaO/CutoffL2.lean
   234  CWFlow/Hairclip/LemmaO/Defs.lean
   255  CWFlow/Hairclip/LemmaO/E1.lean
   477  CWFlow/Hairclip/LemmaO/E1Core.lean
   255  CWFlow/Hairclip/LemmaO/E3.lean
    91  CWFlow/Hairclip/LemmaO/E3Ibp.lean
   111  CWFlow/Hairclip/LemmaO/E3L2.lean
   375  CWFlow/Hairclip/LemmaO/E3Slice.lean
   243  CWFlow/Hairclip/LemmaO/Interp.lean
   278  CWFlow/Hairclip/LemmaO/Mean.lean
   196  CWFlow/Hairclip/LemmaO/NumbersCone.lean
   213  CWFlow/Hairclip/LemmaO/NumbersCore.lean
   196  CWFlow/Hairclip/LemmaO/NumbersFar.lean
    81  CWFlow/Hairclip/LemmaO/NumbersHeadline.lean
    44  CWFlow/Hairclip/LemmaO/OCore.lean
    64  CWFlow/Hairclip/LemmaO/OCoreHolds.lean
    48  CWFlow/Hairclip/LemmaO/OCoreStatement.lean
   158  CWFlow/Hairclip/LemmaO/OFull.lean
    55  CWFlow/Hairclip/LemmaO/OStatement.lean
   245  CWFlow/Hairclip/LemmaO/OneD.lean
   146  CWFlow/Hairclip/LemmaO/Partials.lean
   342  CWFlow/Hairclip/LemmaO/Smoothstep.lean
    84  CWFlow/Hairclip/LemmaO/WP1Check.lean
    62  CWFlow/Hairclip/LemmaO/WP3Check.lean
   349  CWFlow/Hairclip/Lift/JointChart.lean
   226  CWFlow/Hairclip/Lift/PathSmooth.lean
   424  CWFlow/Hairclip/Lift/TipLift.lean
   200  CWFlow/Hairclip/Lift/WindowRoot.lean
   216  CWFlow/Hairclip/M1Angle.lean
   179  CWFlow/Hairclip/M1Assemble.lean
   372  CWFlow/Hairclip/M1FrameLaw.lean
   174  CWFlow/Hairclip/M1Regions.lean
   139  CWFlow/Hairclip/M1Tip.lean
   306  CWFlow/Hairclip/M1TipArc.lean
   100  CWFlow/Hairclip/MaxCDF.lean
   201  CWFlow/Hairclip/ModM/All.lean
   103  CWFlow/Hairclip/ModM/All2.lean
  6719  CWFlow/Hairclip/ModM/Arith.lean
  1239  CWFlow/Hairclip/ModM/Assemble.lean
    77  CWFlow/Hairclip/ModM/Bridges.lean
   348  CWFlow/Hairclip/ModM/Chain.lean
  2430  CWFlow/Hairclip/ModM/Const.lean
   201  CWFlow/Hairclip/ModM/ContSetM.lean
   275  CWFlow/Hairclip/ModM/Core.lean
   128  CWFlow/Hairclip/ModM/E02Block.lean
    64  CWFlow/Hairclip/ModM/E02Block2.lean
    44  CWFlow/Hairclip/ModM/E02Hair.lean
   320  CWFlow/Hairclip/ModM/E0Alg.lean
   250  CWFlow/Hairclip/ModM/E0Aux.lean
    73  CWFlow/Hairclip/ModM/E0Facts.lean
   254  CWFlow/Hairclip/ModM/E0LeadFF.lean
   415  CWFlow/Hairclip/ModM/E0Mod2.lean
    57  CWFlow/Hairclip/ModM/E0Num.lean
   260  CWFlow/Hairclip/ModM/E0Row.lean
   113  CWFlow/Hairclip/ModM/E0State.lean
   402  CWFlow/Hairclip/ModM/E2Mod.lean
   163  CWFlow/Hairclip/ModM/Exports.lean
    73  CWFlow/Hairclip/ModM/Exports2.lean
   517  CWFlow/Hairclip/ModM/FFDerive.lean
   187  CWFlow/Hairclip/ModM/FFields.lean
   572  CWFlow/Hairclip/ModM/Final.lean
   428  CWFlow/Hairclip/ModM/FromHyp.lean
   102  CWFlow/Hairclip/ModM/HDefs.lean
   191  CWFlow/Hairclip/ModM/Iv.lean
   140  CWFlow/Hairclip/ModM/M3Lemmas.lean
   101  CWFlow/Hairclip/ModM/NlPairAll.lean
   212  CWFlow/Hairclip/ModM/NlPairBD.lean
   287  CWFlow/Hairclip/ModM/NlPairBdry.lean
   221  CWFlow/Hairclip/ModM/NlPairChain.lean
   254  CWFlow/Hairclip/ModM/NlPairCont.lean
   140  CWFlow/Hairclip/ModM/NlPairDefs.lean
    91  CWFlow/Hairclip/ModM/NlPairF3.lean
    35  CWFlow/Hairclip/ModM/NlPairFinal.lean
    86  CWFlow/Hairclip/ModM/NlPairFinal2.lean
   304  CWFlow/Hairclip/ModM/NlPairGReg.lean
   378  CWFlow/Hairclip/ModM/NlPairGam.lean
    95  CWFlow/Hairclip/ModM/NlPairIBP1.lean
   227  CWFlow/Hairclip/ModM/NlPairIBP2.lean
    96  CWFlow/Hairclip/ModM/NlPairJet.lean
   140  CWFlow/Hairclip/ModM/NlPairLin.lean
    88  CWFlow/Hairclip/ModM/NlPairLin2.lean
   146  CWFlow/Hairclip/ModM/NlPairM6All.lean
    60  CWFlow/Hairclip/ModM/NlPairM6bAll.lean
   133  CWFlow/Hairclip/ModM/NlPairNum0.lean
    90  CWFlow/Hairclip/ModM/NlPairParam.lean
   231  CWFlow/Hairclip/ModM/NlPairPhi.lean
    59  CWFlow/Hairclip/ModM/NlPairPsiReg.lean
   176  CWFlow/Hairclip/ModM/NlPairPt.lean
   305  CWFlow/Hairclip/ModM/NlPairQRA.lean
   261  CWFlow/Hairclip/ModM/NlPairQRB.lean
   312  CWFlow/Hairclip/ModM/NlPairQRC.lean
   497  CWFlow/Hairclip/ModM/NlPairRed.lean
    62  CWFlow/Hairclip/ModM/NlPairRed2.lean
   129  CWFlow/Hairclip/ModM/NlPairSmooth.lean
   154  CWFlow/Hairclip/ModM/NlPairStmt.lean
   136  CWFlow/Hairclip/ModM/NlPairTaylor.lean
   198  CWFlow/Hairclip/ModM/Pieces.lean
    99  CWFlow/Hairclip/ModM/Solve.lean
   263  CWFlow/Hairclip/ModM/Statement.lean
    36  CWFlow/Hairclip/NormalChart.lean
   210  CWFlow/Hairclip/NormalChartGeom.lean
    98  CWFlow/Hairclip/NormalChartLocal.lean
   183  CWFlow/Hairclip/NormalChartMain.lean
    91  CWFlow/Hairclip/NormalChartStatement.lean
   176  CWFlow/Hairclip/Numerics.lean
    29  CWFlow/Hairclip/P3/All.lean
    60  CWFlow/Hairclip/P3/AllWP27b.lean
   148  CWFlow/Hairclip/P3/Bridge.lean
   110  CWFlow/Hairclip/P3/Close.lean
   104  CWFlow/Hairclip/P3/EIInt.lean
   275  CWFlow/Hairclip/P3/Energy.lean
   268  CWFlow/Hairclip/P3/Evolution.lean
   167  CWFlow/Hairclip/P3/Fields.lean
   133  CWFlow/Hairclip/P3/Glue.lean
   131  CWFlow/Hairclip/P3/Gronwall.lean
   163  CWFlow/Hairclip/P3/InductionA.lean
   216  CWFlow/Hairclip/P3/InductionB.lean
   164  CWFlow/Hairclip/P3/LimitSmooth.lean
   188  CWFlow/Hairclip/P3/Main.lean
   115  CWFlow/Hairclip/P3/P3Statement.lean
   151  CWFlow/Hairclip/P3/Sob.lean
   101  CWFlow/Hairclip/P3/Step7.lean
   130  CWFlow/Hairclip/P3/Step7Conv.lean
   173  CWFlow/Hairclip/P3/Step7Poly.lean
   291  CWFlow/Hairclip/P3/Steps.lean
   202  CWFlow/Hairclip/P3/StepsAlg.lean
   377  CWFlow/Hairclip/P3/StepsPt.lean
    48  CWFlow/Hairclip/P3/UniformShift.lean
    34  CWFlow/Hairclip/Prelude.lean
   132  CWFlow/Hairclip/RescaledFrame.lean
    62  CWFlow/Hairclip/RescaledFrameStatement.lean
     8  CWFlow/Hairclip/SA/All.lean
   386  CWFlow/Hairclip/SA/Consts.lean
   158  CWFlow/Hairclip/SA/Defs.lean
   151  CWFlow/Hairclip/SA/Hyp.lean
    49  CWFlow/Hairclip/SA/RampChartI.lean
   227  CWFlow/Hairclip/SA/Statement.lean
    25  CWFlow/Hairclip/SAD1/All.lean
    24  CWFlow/Hairclip/SAD1/All2.lean
   221  CWFlow/Hairclip/SAD1/Asm0Forc.lean
   278  CWFlow/Hairclip/SAD1/Asm0Lit.lean
   122  CWFlow/Hairclip/SAD1/Asm0Main.lean
   426  CWFlow/Hairclip/SAD1/Asm0Src.lean
   423  CWFlow/Hairclip/SAD1/Asm0Time.lean
   222  CWFlow/Hairclip/SAD1/Asm1Forc.lean
   294  CWFlow/Hairclip/SAD1/Asm1Lit.lean
    68  CWFlow/Hairclip/SAD1/Asm1Main.lean
   335  CWFlow/Hairclip/SAD1/Asm1Src.lean
   128  CWFlow/Hairclip/SAD1/Asm1Stmt.lean
   185  CWFlow/Hairclip/SAD1/Asm1Time.lean
   225  CWFlow/Hairclip/SAD1/Asm2Forc.lean
   183  CWFlow/Hairclip/SAD1/Asm2LB.lean
   208  CWFlow/Hairclip/SAD1/Asm2LBDiv.lean
   206  CWFlow/Hairclip/SAD1/Asm2LBId.lean
   361  CWFlow/Hairclip/SAD1/Asm2Lit.lean
   268  CWFlow/Hairclip/SAD1/Asm2LitHead.lean
    86  CWFlow/Hairclip/SAD1/Asm2Main.lean
   358  CWFlow/Hairclip/SAD1/Asm2Src.lean
   213  CWFlow/Hairclip/SAD1/Asm2Stmt.lean
   389  CWFlow/Hairclip/SAD1/Asm2Time.lean
   134  CWFlow/Hairclip/SAD1/ChartTrue.lean
   245  CWFlow/Hairclip/SAD1/Coef.lean
   333  CWFlow/Hairclip/SAD1/ConvCalc.lean
   512  CWFlow/Hairclip/SAD1/ConvCore.lean
   201  CWFlow/Hairclip/SAD1/ConvCore3.lean
   106  CWFlow/Hairclip/SAD1/ConvStatement.lean
   239  CWFlow/Hairclip/SAD1/ConvStatement2.lean
    94  CWFlow/Hairclip/SAD1/ConvStatement3.lean
   214  CWFlow/Hairclip/SAD1/ConvTrue.lean
   214  CWFlow/Hairclip/SAD1/Cutoff.lean
   475  CWFlow/Hairclip/SAD1/DivAlg.lean
   300  CWFlow/Hairclip/SAD1/DivAlg2.lean
   472  CWFlow/Hairclip/SAD1/DivCut.lean
   382  CWFlow/Hairclip/SAD1/EnergyId.lean
   403  CWFlow/Hairclip/SAD1/EnergyIdT.lean
    87  CWFlow/Hairclip/SAD1/HypT.lean
   404  CWFlow/Hairclip/SAD1/Jets.lean
   281  CWFlow/Hairclip/SAD1/JetsR.lean
   219  CWFlow/Hairclip/SAD1/LevelAt.lean
   226  CWFlow/Hairclip/SAD1/LevelAtT.lean
   152  CWFlow/Hairclip/SAD1/LevelBound.lean
   173  CWFlow/Hairclip/SAD1/LevelBoundT.lean
   345  CWFlow/Hairclip/SAD1/NumD1.lean
   139  CWFlow/Hairclip/SAD1/NumD1Basis.lean
    99  CWFlow/Hairclip/SAD1/NumD1Comps.lean
   304  CWFlow/Hairclip/SAD1/NumD1L2.lean
   203  CWFlow/Hairclip/SAD1/NumD1L2Basis.lean
   118  CWFlow/Hairclip/SAD1/NumD1L2Comps.lean
   148  CWFlow/Hairclip/SAD1/NumD1L2Link.lean
   479  CWFlow/Hairclip/SAD1/NumD1Link.lean
   139  CWFlow/Hairclip/SAD1/PW0Base.lean
   540  CWFlow/Hairclip/SAD1/PW0Coef.lean
   400  CWFlow/Hairclip/SAD1/PW0Final.lean
    87  CWFlow/Hairclip/SAD1/PW0Gen.lean
   243  CWFlow/Hairclip/SAD1/PW0Int.lean
   317  CWFlow/Hairclip/SAD1/PW0Num.lean
   171  CWFlow/Hairclip/SAD1/PW0Piece.lean
   184  CWFlow/Hairclip/SAD1/PW0PieceR.lean
   181  CWFlow/Hairclip/SAD1/PW0Pt.lean
   368  CWFlow/Hairclip/SAD1/PW0Ramp.lean
   124  CWFlow/Hairclip/SAD1/PW0Rate.lean
   151  CWFlow/Hairclip/SAD1/PW0Rate2.lean
   138  CWFlow/Hairclip/SAD1/PW0Split.lean
   232  CWFlow/Hairclip/SAD1/PW0Ytil.lean
   195  CWFlow/Hairclip/SAD1/PW1Asm.lean
   308  CWFlow/Hairclip/SAD1/PW1Base.lean
   124  CWFlow/Hairclip/SAD1/PW1Coef.lean
   316  CWFlow/Hairclip/SAD1/PW1Cut.lean
   115  CWFlow/Hairclip/SAD1/PW1CutNum.lean
   212  CWFlow/Hairclip/SAD1/PW1CutPt.lean
    77  CWFlow/Hairclip/SAD1/PW1CutYoung.lean
   141  CWFlow/Hairclip/SAD1/PW1Final.lean
   345  CWFlow/Hairclip/SAD1/PW1L4.lean
   245  CWFlow/Hairclip/SAD1/PW1L4Defs.lean
   186  CWFlow/Hairclip/SAD1/PW1L4Gen.lean
   169  CWFlow/Hairclip/SAD1/PW1L4Main.lean
   147  CWFlow/Hairclip/SAD1/PW1Main.lean
   467  CWFlow/Hairclip/SAD1/PW1Main2.lean
   156  CWFlow/Hairclip/SAD1/PW1Out.lean
   137  CWFlow/Hairclip/SAD1/PW1OutPt.lean
   275  CWFlow/Hairclip/SAD1/PW1Rate.lean
   132  CWFlow/Hairclip/SAD1/PW1Spec.lean
   116  CWFlow/Hairclip/SAD1/PW1Split.lean
    91  CWFlow/Hairclip/SAD1/PW1Sum.lean
   168  CWFlow/Hairclip/SAD1/PW1Ytil.lean
   323  CWFlow/Hairclip/SAD1/PW2Asm.lean
   469  CWFlow/Hairclip/SAD1/PW2Base.lean
   513  CWFlow/Hairclip/SAD1/PW2Coef.lean
    67  CWFlow/Hairclip/SAD1/PW2Cross.lean
   402  CWFlow/Hairclip/SAD1/PW2CrossCore.lean
   310  CWFlow/Hairclip/SAD1/PW2Cut.lean
   168  CWFlow/Hairclip/SAD1/PW2CutBasis.lean
   328  CWFlow/Hairclip/SAD1/PW2CutFTC.lean
   226  CWFlow/Hairclip/SAD1/PW2CutNum.lean
   227  CWFlow/Hairclip/SAD1/PW2CutPt.lean
   127  CWFlow/Hairclip/SAD1/PW2CutSplit.lean
    52  CWFlow/Hairclip/SAD1/PW2Final.lean
   105  CWFlow/Hairclip/SAD1/PW2L4.lean
   238  CWFlow/Hairclip/SAD1/PW2L4Defs.lean
   168  CWFlow/Hairclip/SAD1/PW2L4Gen.lean
   196  CWFlow/Hairclip/SAD1/PW2L4Main.lean
   345  CWFlow/Hairclip/SAD1/PW2Main.lean
   329  CWFlow/Hairclip/SAD1/PW2Main2.lean
   355  CWFlow/Hairclip/SAD1/PW2Num.lean
    89  CWFlow/Hairclip/SAD1/PW2NumB.lean
    96  CWFlow/Hairclip/SAD1/PW2NumC.lean
   223  CWFlow/Hairclip/SAD1/PW2Out.lean
   162  CWFlow/Hairclip/SAD1/PW2OutBasis.lean
    98  CWFlow/Hairclip/SAD1/PW2OutCst.lean
   323  CWFlow/Hairclip/SAD1/PW2OutFTC.lean
   216  CWFlow/Hairclip/SAD1/PW2OutInt.lean
   210  CWFlow/Hairclip/SAD1/PW2OutJets.lean
   726  CWFlow/Hairclip/SAD1/PW2OutPt.lean
   221  CWFlow/Hairclip/SAD1/PW2OutTools.lean
   355  CWFlow/Hairclip/SAD1/PW2Phi.lean
   155  CWFlow/Hairclip/SAD1/PW2PhiAux.lean
   386  CWFlow/Hairclip/SAD1/PW2PhiCore.lean
    89  CWFlow/Hairclip/SAD1/PW2PhiTrue.lean
    55  CWFlow/Hairclip/SAD1/PW2Q.lean
   292  CWFlow/Hairclip/SAD1/PW2Rate.lean
   364  CWFlow/Hairclip/SAD1/PW2Reg.lean
   211  CWFlow/Hairclip/SAD1/PW2S33.lean
   265  CWFlow/Hairclip/SAD1/PW2S33Cut.lean
   290  CWFlow/Hairclip/SAD1/PW2S33Defs.lean
   193  CWFlow/Hairclip/SAD1/PW2S33Gen.lean
   365  CWFlow/Hairclip/SAD1/PW2S33Piece.lean
   235  CWFlow/Hairclip/SAD1/PW2Spec.lean
   111  CWFlow/Hairclip/SAD1/PW2Split.lean
    93  CWFlow/Hairclip/SAD1/PW2Sum.lean
    51  CWFlow/Hairclip/SAD1/PW2W.lean
   166  CWFlow/Hairclip/SAD1/PW2Ytil.lean
   214  CWFlow/Hairclip/SAD1/TheoremT.lean
   192  CWFlow/Hairclip/SAD1/TimeInt.lean
    70  CWFlow/Hairclip/SAD1/TipCert.lean
   229  CWFlow/Hairclip/SAD1/Transport.lean
   183  CWFlow/Hairclip/SAD1/UEq.lean
   147  CWFlow/Hairclip/SAD1/UEqT.lean
   202  CWFlow/Hairclip/SAD1/Xi3.lean
    23  CWFlow/Hairclip/SAProof/All.lean
   105  CWFlow/Hairclip/SAProof/CoreSobolev.lean
    32  CWFlow/Hairclip/SAProof/Int.lean
   115  CWFlow/Hairclip/SAProof/Leaf.lean
   155  CWFlow/Hairclip/SAProof/LeafBox.lean
    69  CWFlow/Hairclip/SAProof/LeafCore.lean
    89  CWFlow/Hairclip/SAProof/LemmaD.lean
   101  CWFlow/Hairclip/SAProof/LemmaL.lean
   172  CWFlow/Hairclip/SAProof/LemmaLPw.lean
   144  CWFlow/Hairclip/SAProof/Phi.lean
   158  CWFlow/Hairclip/SAProof/ThmAB.lean
   212  CWFlow/Hairclip/Shrinker.lean
   106  CWFlow/Hairclip/ShrinkerSanity.lean
    19  CWFlow/Hairclip/Toolkit/All.lean
   156  CWFlow/Hairclip/Toolkit/CutoffIBP.lean
    66  CWFlow/Hairclip/Toolkit/HairKWIR.lean
   133  CWFlow/Hairclip/Toolkit/Interp.lean
   347  CWFlow/Hairclip/Toolkit/Sobolev.lean
   264  CWFlow/Hairclip/Toolkit/WL2.lean
    14  CWFlow/Hairclip/Toolkit2/All.lean
   168  CWFlow/Hairclip/Toolkit2/Comparison.lean
   213  CWFlow/Hairclip/Toolkit2/Integrate.lean
   159  CWFlow/Hairclip/Toolkit2/LayerCake.lean
   138  CWFlow/Hairclip/Toolkit2/SupFree.lean
   157  CWFlow/Hairclip/Toolkit2/WindowSobolev.lean
    67  CWFlow/Hairclip/U1/Check.lean
    95  CWFlow/Hairclip/U1/Defs.lean
    62  CWFlow/Hairclip/U1/GraphStatement.lean
   185  CWFlow/Hairclip/U1/ModStatement.lean
   208  CWFlow/Hairclip/U1/U1Statement.lean
    60  CWFlow/Hairclip/U1P/All.lean
    31  CWFlow/Hairclip/U1P/All2.lean
   261  CWFlow/Hairclip/U1P/BmodC.lean
   254  CWFlow/Hairclip/U1P/Chart.lean
   129  CWFlow/Hairclip/U1P/ContSetMod.lean
   104  CWFlow/Hairclip/U1P/GS4A.lean
   289  CWFlow/Hairclip/U1P/GS4B.lean
   165  CWFlow/Hairclip/U1P/GS4C.lean
   108  CWFlow/Hairclip/U1P/GS4D.lean
    91  CWFlow/Hairclip/U1P/Glue.lean
   144  CWFlow/Hairclip/U1P/Graph.lean
   103  CWFlow/Hairclip/U1P/Graph2.lean
   121  CWFlow/Hairclip/U1P/Join.lean
    86  CWFlow/Hairclip/U1P/Misc.lean
   241  CWFlow/Hairclip/U1P/ModA.lean
    56  CWFlow/Hairclip/U1P/ModB.lean
   234  CWFlow/Hairclip/U1P/ModC.lean
   154  CWFlow/Hairclip/U1P/ODE.lean
   108  CWFlow/Hairclip/U1P/PInt.lean
   234  CWFlow/Hairclip/U1P/RayBase.lean
   291  CWFlow/Hairclip/U1P/RayFamily.lean
   378  CWFlow/Hairclip/U1P/RayFamilyV.lean
   201  CWFlow/Hairclip/U1P/RayUnique.lean
   123  CWFlow/Hairclip/U1P/Slice.lean
   230  CWFlow/Hairclip/U1P/Slow.lean
   367  CWFlow/Hairclip/U1P/U1A.lean
   284  CWFlow/Hairclip/U1P/U1B.lean
   212  CWFlow/Hairclip/U1P/U1C.lean
   111  CWFlow/Hairclip/U1P/U1CStatement.lean
   248  CWFlow/Hairclip/U1P/U1D.lean
   106  CWFlow/Hairclip/U1P/U1DBridge.lean
   172  CWFlow/Hairclip/U1P/U1DGlue.lean
   229  CWFlow/Hairclip/U1P/U1DV.lean
    66  CWFlow/Hairclip/U1P/U1DVStatement.lean
   326  CWFlow/Hairclip/U1P/U1E.lean
   197  CWFlow/Hairclip/U1P/U1Main.lean
   126  CWFlow/Hairclip/U1P/U1R.lean
   157  CWFlow/Hairclip/U1P/U1W.lean
   112  CWFlow/HairclipGlue/OfFlow.lean
    33  CWFlow/HairclipGlue/SymInst.lean
   196  CWFlow/Interp/BallHamilton.lean
   347  CWFlow/Interp/BallInterp.lean
   299  CWFlow/Interp/BallPotential.lean
   143  CWFlow/Interp/ClosureExt.lean
   171  CWFlow/Interp/EnergyGronwall.lean
   357  CWFlow/Interp/Hamilton.lean
   625  CWFlow/Interp/HamiltonStep.lean
   224  CWFlow/Interp/Jets.lean
    99  CWFlow/Interp/LogConvex.lean
   432  CWFlow/Interp/OdeJet.lean
   623  CWFlow/Interp/OdeTower.lean
   318  CWFlow/Interp/ParamInverse.lean
   262  CWFlow/Interp/RadialLift.lean
   219  CWFlow/Interp/RayLift.lean
   192  CWFlow/Interp/RealLemmas.lean
    92  CWFlow/Interp/SupBall.lean
   287  CWFlow/Interp/SupBound.lean
   326  CWFlow/Interp/ThreeOrders.lean
   212  CWFlow/Interp/TowerBound.lean
   105  CWFlow/Moser/Chart.lean
   137  CWFlow/Moser/Field.lean
   231  CWFlow/Moser/Flow.lean
   194  CWFlow/Moser/Forms.lean
   165  CWFlow/Moser/Natural.lean
   344  CWFlow/Moser/Theorem.lean
   124  CWFlow/Moser/Transfer.lean
   140  CWFlow/Scalar/Flat.lean
   163  CWFlow/Scalar/Graph.lean
   187  CWFlow/Scalar/GraphTime.lean
   125  CWFlow/Scalar/Invariance.lean
   222  CWFlow/Scalar/JetFunction.lean
   305  CWFlow/Scalar/JetRec.lean
   134  CWFlow/Scalar/LinearChange.lean
    57  CWFlow/Scalar/Multilinear.lean
   195  CWFlow/Scalar/Pointwise.lean
    58  CWFlow/Scalar/PotFamily.lean
   349  CWFlow/Scalar/Principal.lean
   136  CWFlow/Scalar/Reparam.lean
    64  CWFlow/Scalar/Smooth.lean
    93  CWFlow/Scalar/Symm4.lean
    53  CWFlow/Scalar/TaylorComp.lean
    60  CWFlow/Weinstein/Bridge.lean
    85  CWFlow/Weinstein/Cn.lean
   238  CWFlow/Weinstein/Coord.lean
   132  CWFlow/Weinstein/Existence.lean
   238  CWFlow/Weinstein/Global.lean
   235  CWFlow/Weinstein/Glue.lean
    95  CWFlow/Weinstein/Interface.lean
    96  CWFlow/Weinstein/Lift.lean
    78  CWFlow/Weinstein/Overlap.lean
   129  CWFlow/Weinstein/ZeroSection.lean
```
