# P2ASM: interfaces of `BaseCert -> Cert4P2 S1Ex.S1 Main.DF3` (Dec 24)

Target: `P2A/Assembly.lean : cert4P2_of_base (HB : BaseCert) : Cert4P2 S1Ex.S1 Main.DF3`. No remaining interface hypothesis: the regularity of the base
(first version: hypothesis `BaseSlabStmt`) is now the theorem `P2A.slabB`, from `P2B.treg`.
Status of the compilation: LOG.md (this file does not claim it).

## 1. Who supplies what
| step | theorem | file (owner) |
|---|---|---|
| `Cert4P2` from the dichotomy at one time | `P2T.cert4P2_of_energy`, `normCert_of`, `energy_norms` | P2T/Norms, Link (P2T) |
| P1End -> jets of the flow angle, length L, turning 2 pi | `P2A.gauge_scJ/full/tot` | P2A/Gauge (P2ASM) |
| initial N0, N4, half length from C7 | `P2A.start_norms` | P2A/Start (P2ASM) |
| existence to the end, or up to every T' < T | `P2.clock_slabs` with `P2A.clockRHS_feed` | P2/Clock (P2L1), P2A/Rhs (P2ASM) |
| the flow is a `FlowSlab` | `P2.flowSlab`, sign change `P2A.flowSlab_neg` | P2/Flow (P2L1), P2A/Rhs |
| the base is a `BaseSlab` | `P2K.SlabData.treg`, `TReg.baseSlab` -> `P2A.slabB` | P2B/Slab, Inst (P2CERT) |
| coercivity C2 -> `RicCert` | `P2K.ric_of_cert`, `thW_ge` -> `P2A.slabCert_of` | P2K (P2ASM) |
| bounds of levels 0, 4 on all slabs | `P2.p2_bounds` -> `P2A.run` (grid cut at the end of the solution) | P2/Assemble (P2L1), P2A/Run |
| ln(lam/lam~) <= 6e-10 | `P2.slab_drift` -> `P2A.run`, `scale_le` | P2/Assemble, P2A/Run |
| clock: t(s) - ts <= 8.075e-6 | C5 -> `P2A.clock_le` | P2A/Run |
| n1, n2, n3 at the end | `P2.sup_bounds` (field `Mid`) -> `final_norms` | P2/Sup, P2A/Assembly |
| bending energy bounded in the second alternative | `P2.energy_le` -> `energy_good` | P2/Feedback, P2A/Assembly |

## 2. Mismatches found
Open (owner has to act):
| # | mismatch | owner |
|---|---|---|
| 1 | CERTS_v3 (5) uses Cc = 4e10, Phi4 = 3.3e-15. P2L1 needs Phi4 >= 6e-15, and with Cc = 4e10 the final N4 exceeds 1.2e-6. `BaseCert` has Cc = 2.6e10, Phi4 = 7e-15 (end sum 1.046e-12 <= 1.44e-12, exact arithmetic). `Arith4` with these numbers is not certified; the only support is P2L1's estimate Kf = 3.1e9, Ks = 4. | P2CERT |
| 2 | CERTS_v3 C1, C4 are lists in words. The premise is the Lean text: `SupCert`, `Zone0`, `LamNum`, `Cert4`, `Wt4`, `FullNum`, `Arith4`, `Maj.OK`, `WtN`. Every field needs a certified row, including the integrability fields iU, iU2. | P2CERT |
| 3 | New clauses not in CERTS_v3: `size` (l <= 371000, abs k <= 9 on [0, 1.9 l]), C.gk <= 1.9, C.m <= 1, `finWt` (WtN 1.81 2.47 3.2 with some kappa >= 0 at l(180, 1)), `finLam` with factor 1 + 1e-9. | P2CERT |
| 4 | `JointCert` fields (eps, d0, d4, K0, K4, Ke) with D0 = 1e-27, D4 = 2e-15 at all 178 joints; `jointX`; `jointLam` is on the exponent (difference <= 1e-29), CERTS_v3 has the ratio. | P2CERT |
| 5 | C7 in CERTS_v3 is "for every th in the ball". Here finite: norm of the centre plus norm of the ball, for each L in the L-interval (`SwitchCert`). c7.py computes the two parts; the clauses have to be read off in this form. | P2CERT |
| 6 | C6: `NormNum`, `TipCert`, `RayCert`, `CylCert` with base `baseOf (D 180) U dg 377000`, weights `Wg rW`, numbers `nF`; X1 <= (1 - 1e-7) l; Xm = 370100. | P2CERT |

Resolved in P2A:
| # | mismatch | resolution |
|---|---|---|
| 7 | sign: `flowSlab` has theta = +scJ, base and transfer have -scJ | `flowSlab_neg`, `feed`; `P2.Grhs` (+scJ) is not used |
| 8 | `p2_bounds` needs complete slabs, the solution stops at any s | `grid_cut`, `baseSlab_mono`, `slabCert_mono` (degenerate last slab allowed). `P2/Final.lean` does the same for an abstract flow; not needed here |
| 9 | slab coordinate s in [-1, 1] versus time tau | tau = 2/dt slope; `sOf`, `bthT`, `blT`, `blamT` carry the factor 2/dt |
| 10 | hand-off norms: with N4 = 1.5e-6 the chain for n1, n2, n3 fails | `sup_bounds` is applied a second time with N4 <= 1.2e-6 (checks S1, S2, S3 exact: ratios 0.99993, 0.99979, 0.819) |
| 11 | n3 norm for the amended `RayCert.h3` | `RayCert ... (Wg rW 3) (nF 3)`, produced by `energy_norms` |

## 3. Points of the task
- One base: `BaseCert` has one `D` and one `X` under one existential; all fields refer to them.
- Dichotomy: if the solution reaches tau = tg 179, hand-off; otherwise it reaches every T' < T, so T <= ts + 8.075e-6, and the energy is bounded by 100*1409800/6e-5 (or its value at ts).
- Class of the flow: `IsCDF (Ioo 0 T)`, `SymAbout` about 0, moved to pi by `symAbout_pi`; nothing else about the flow is assumed.
- Thin rooms: S1 and S2 in line 10 (7e-5 and 2e-4 relative); Y0 (1.0301e-24 against 1.0302e-24).
