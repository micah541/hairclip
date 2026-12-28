# REDUX log (resumable)
Task: remove the hand reductions R3, R4, R5, R10, R11, R12 of TRUST_LEDGER section 4 and the list of S1LINK (sweep tails, alpha monotone, W unimodal, sup by cells).
Rules: python `~/venv/bin/python3 -I -B`, nice 19, one process, < 800 MB; Lean only lq_hc.sh; new Lean files only in Hairclip/Redux/; S1LINK, INDEP_CHECK and the proof tree read only.

## 1. Inventory (hand argument; rows; removal)
| id | exact hand argument in S1LINK/scripts | rows | removal |
|---|---|---|---|
| R3 | the per-cell sup is an integrable majorant; its integral is the sum of cell sup^2 times int W (or int W Phi, Phi at the right cell end) | `hd_A0/B0/EA1` (eit2), `ChartNum.ramp_chi`, `NumNl0.sm0/1` | (b) Lean `Redux/StepFn`: finite step function; field from finite list of cell bounds |
| R4 | own power series of `Top^k Fx - D^k b` equals the Lean CE expression `ECE k` (compared at points only) | `ChartNum` core, shell, ramp (k<=4, B_k2..B_k4, EQ) | (a) exact polynomial identity, Lean text of TipRay/Jets.lean parsed, no sampling |
| R5a | \|a P1 + a^2 P2\| <= A\|P1\| + A^2\|P2\|; coefficient polynomials with nonnegative coefficients evaluated at A | cert1 (GS2Cells, DProfFacts(C), wnorm, agC/agS), e02 drift, shell P/P2sq/dD, NAB | (a) alpha as an interval variable [-A,A] |
| R5b | W(ln r) unimodal in r | launch c3, sweeps SW_* | (a) direct branch and bound over all variables |
| R5c | W <= e^{1.2}(y/Y)^4 beyond the last grid point | sweep tails ST_* | (a) variable v = Y_N/Y in [0,1], whole tail is one box |
| R5d | P-Q-R<=1, Q+R<=1, g b0/56^4<=1 | kGam1Theta, G1_Theta_phi, kap_Theta_phi | (a) direct branch and bound in the two compact charts |
| R5e | tails of sum W(sigma0+i l1) and of int W e^{-2s} beyond +-12 | qD, int_W_em2s, int_W_integrable (HAND) | (b) Lean `Redux/WeightTail` |
| R5f | numerical range of numpy floats with factor 1+1e-12 | SW_* | (a) arb |
| R10 | Q0,P1,P2,Q1,Q2 of nl0.py = literal QR etc. (one-point finite difference test) | all NumNl0 rows | (a) exact identity in the differential polynomial ring from the Lean text |
| R11 | outside of the main box: degree <= 2 of totS in (D4,V4), faces | CellsCert march, anchor | (b) Lean `Redux/Outer` from HJWN radial lemmas |
| R12 | identity Phi_F = a R_psi + a^2 R_h + ... | NOT used by this program (literal PhiF, alpha Taylor + Lagrange); left: PhiF(0) = 0 checked at 4 points, Minkowski | (a) exact identity mod the S1 system |
| K  | kernels of numu.py rewritten in P,Q,R,F,u (selftest at random points) | QLinkL kernels, QLinkOuter, c2, c3, kCprime | (a) exact identity from the Lean text (also item 4) |
| C  | cancellation of the alpha^1 coefficient with gA/gB (5 points), difference = 0 at alpha=0 | NumE0N RA2/RB2, alin rows | (a) exact identity |

## 2. Progress
Done, by row (labels: [cert] arb outward, double run identical, negative run fails as required; [Lean] rc 0 and clean axioms unless the table in section 7 says otherwise).
- R4 [exact]: `scripts/id_chart.py`, 32 identities: N_i, P_i (i <= 4) and E_k - D^k b (k <= 4) of `chart.py` = `NJ`, `PJ`, `ECE`, `Dat`, `dEB22` as read from TipRay/CE.lean, Jets.lean, Split.lean. No points.
- R5a [Lean] `Redux/Env.lean`: `drift_of_max` (exact field), `abs_quad_le`, `abs_quad_add_le`, `sq_quad_le` (monotonicity used by GS2Cells, DProfFacts(C), wnorm, shell).
- R5b, R5c, R5d, R5f [cert] `scripts/rdx_numu.py`: direct branch and bound in all variables, tail as one box, arb only. All rows pass with the existing literals.
- R5e [Lean] `Redux/WeightTail.lean`: `int_W_em2s_of` (integral over [-12,12] plus two exponentials), `qD_of` (80 terms plus a geometric tail). Integrability of W e^{-2s} was already in CertRed/IntW.lean.
- R3 / review finding 4 [Lean] `Redux/StepFn.lean`, `Redux/Envelope.lean`: explicit step function; `ramp_chi_of_cells`, `remL1_of_cells`.
- R10 [exact] `scripts/id_nl0.py`: 21 identities, Q0, Q1, Q2 (first and mixed derivatives) and dC_i (alpha^0, 1, 2) of `nl0.py` = literal `QR`, `dF` of ModM/NlPairDefs.lean. The arrangement Lambda = sum (-1)^i (C_i Psi)^(i) is read in the source.
- R11 / finding 3 [Lean] `Redux/CellsSplit.lean`: `cellsCert_of_N : CellsCertN T -> CellsCert totS T`; [cert] `scripts/rdx_cells.py`: `CellsCertN Cells.A15.table` holds (compact box D4, V4 <= 256 scales; radial test on two faces).
- R12: closed. `GraphOp.Fgr_zero` proves F(0) = 0 in Lean; the cancellation at order alpha with gA, gB is part of `Redux/Quot.lean`; own program uses the literal PhiF, no expansion of Phi_F.
- K [exact] `scripts/id_kernel.py`: 67 kernel identities of `numu.py` against the Lean text.
- Finding 5 [Lean] `Redux/ChiDeriv.lean`: `chi_deriv_le`, `strip_of_num` (field `NumE0T.strip` without the chi' clause).
- Finding 2 [Lean], conclusion = the field, premise = what the program evaluates (nothing vanishes at alpha = 0 any more):
  | field | theorem | premise | program |
  |---|---|---|---|
  | cdr, mstrip | `cdr_of_deriv`, `mstrip_of_deriv` | bounds of d/dalpha | e02 `alin` |
  | alin | `alin_of_deriv` | quadratic form: d/dalpha; the other three: f'(0) + alpha/2 f''(beta) | e02 `alin`, `alin2` |
  | c3s | `c3s_of_partials` | third partials on the box, T_ijl = i!j!l! C3S | e02 `c3s` |
  | cf | `cf_of_partials` | first, second partials at 0, third at 0 and their gradient on the box, one polynomial inequality | e02 `cf` (coefficient by coefficient) |
  | ra2, rb2 | `ra2_of_quot`, `rb2_of_quot` | norm of the explicit quotient `quE` | new `scripts/rdx_quot.py` [cert]: 26.7187 <= 26.9025, 1.5698 <= 5.4998, alpha in 8 interval cells |
  | lin, sl, off | `lin_of_cells`, `sl_of_cells`, `off_of_cells` | cell bounds of dLambda/dalpha(0) and of the second derivative | nl0 `LAM(x,1)`, `LAM(x,2)` |

## 3. Item 3: is the S1 of Cert4P2 the S1 of the step-4 programs?
Programs that read S1 profile data: `prof_tight.txt`, `ext_tip/prof_tip.txt` (S1PROF of the coherent H1 runs), `ext813_prof.txt`, `hstail.profile_bounds`, tip ball TT / S1TT. Readers: t9h/{s1chart,s1chart2,h1,h1dt,win,clam,ift}.py; v33/{b0_dprof,f12_sliver,n1_chart,win_arb,h2f_win}.py; v38/{GS_tau1,GS_boot_v4c,n1_chart,f12_sliver}_v38.py; v40/tools/sigtip_assert.py; v42/rep_knots.py; v43/clam_wide.py; outA5.txt through c4fun/ibp_boxes. K0, DS1 occur elsewhere only as gauge constants.
Answer [cert] (`scripts/s4prof.py`, twice): YES. Every centre enclosure (51246 + 51246 + 25000 rows, 4 components, and theta up to one common constant) contains the Lean S1; both tip balls contain it; all tail envelopes from sigma = 8 to 76 dominate it (largest ratio 0.942; beyond 76 by S1Facts).
DEFECT found: the HULL columns of the CAPD tables do not cover the true profile between the nodes (deficit up to 3.6e-8 in q, 2.4e-8 in p, 6e-9 in k, k', theta; ext813: 9e-13). They are used directly by `S1.hull` / `chart_ball` (H1 cells, h1dt, GS_boot, GS_tau1), and in `state()` only in a cubic remainder. Rerun of these programs with all hulls enlarged by 1e-7: see section 5.

## 4. Review finding 1: the Newton chain, exact statement and cost
Notation: (Sys) k'=m, m'=p/4, p'=-kq, q'=1+kp; m(0)=q(0)=0. z=(k(0),p(0)); Phi_X(z)=(k,m)(X;z). H = 1/16.
Input from Lean (`S1Facts` of S1): |k(0)-k0|<=r0, |p(0)-p0|<=r1; (Sys) for x>=0; for sigma=x+sigmaTip>=Sx: |k|<=HH en, |m|<=(15/8) HH en, |q-sigma|<=vr en^2, en=exp(-(3 mu^4-3(15/8)^4)), mu=(sigma/4)^(1/3).
What `chain.py` certifies, for each (X,N) of the list 29,29,33,...,69,73,77,81,81, with the current box Z = c + [-r,r]:
 (N1) balls u_i, i<=16X, that contain the solution of (Sys) at iH for every z in Z (Taylor step of order N with a remainder from an a priori box);
 (N2) balls V_i that contain the solution of the variational system V' = DF(u(x)) V, V(0) = d(u(0))/dz, for every z in Z;
 (N3) Phi_X(z*) - Phi_X(c) = J (z*-c) for some J in the ball V_X. Here the mean value theorem along the segment and the smooth dependence on z are used. THIS IS THE STEP OUTSIDE LEAN;
 (N4) z*-c = Y(d-Phi_X(c)) + (1-YJ)(z*-c), d in the tail ball: the new box. Result: radii 3.1e-105 and 4.2e-104.
 Then (N5): the pieces of `prof_sf*.pkl` enclose k, m, p, q on [0,80] with radius below 1e-100, sigmaTip = q(X)-X+-vr en^2, theta_oo.
Lean theorem 1 ("S1Facts + finite interval data => refined box"). No derivative of the flow is needed: for two solutions u*, u_c the difference satisfies D' = A(x)D with A = DF at the midpoint (F is quadratic: exact), D = J(x)(z*-c), J the matrix solution of J' = AJ. So N3 is algebra plus uniqueness for one linear ODE.
 Parts: difference identity and J (150-250 lines), Taylor step with a priori box for a polynomial ODE in 4 + 8 unknowns (400-700; `S1Ex/Step.lean`, `Tube.lean` cover the 4 unknown case), induction over the pieces (150), Newton algebra and the tail ball (150), conclusion for pieces and sigmaTip (150-250). Total 1.0-1.5k lines, 20-35 agent-hours [est]. The certified interval data (N1, N2) stay outside, about 1300 steps.
Lean theorem 2, RECOMMENDED: no Newton step. Run the finite part of S1Ex a second time on the same solution with finer data (end point Sx about 40 instead of 26.4, tail there HH en about 1e-29; degree about 45, integers of twice the length). `run_tube`, `piece_int` and the tail theorem are stated for arbitrary piece lists; new are the data and one more conjunct in `exists_S1`. Result: polynomial pieces with radius about 1e-26 for S1 itself, all in the kernel; then chain.py disappears from the trust list, and `prof_sf.pkl` is replaced by the Lean pieces. Cost: 300-700 lines of Lean + about 8k generated lines, kernel time perhaps 10-25 min (now 105 s), 12-20 agent-hours [est]. To test first (1 h, Python): radius reached and size of the integers; whether the thin rows close at 1e-26 (they fail at 1e-13, close at 1e-100; the thinnest room is one rounding of a double, so 1e-20 should be enough). Open point: `S1 := choose exists_S1`, so the extra conjunct must go into that statement (one existing file changes) or a uniqueness lemma is needed.
Not started, as ordered.

## 6. Item 4: what is left as transcription (Lean statement to script)
A premise field = expression + domain + direction + literal. "expr" says how the expression reaches the program.
| family | script | expr | domain, literal |
|---|---|---|---|
| CellsCertN, HJWCertN | cells.py, rdx_cells.py | parsed from Lean | table parsed; faces and scale of the box by hand (few lines) |
| NumE0T cf, alin, cdr, mstrip, c3s; NumE02T; NumGard | e02.py | parsed (`TcC`, `cdrF`, `cC`..) | ranges by hand; derivative orders = `pdv`, `deriv` of the Redux premises by hand |
| NumE0N, NumE0T drift, strip | e02.py, rdx_quot.py | by hand (about 10 formulas) | by hand |
| NumEIW, NumEIT | eiw.py, eit.py, eit2.py | sups parsed; W-integrals partly by hand | by hand |
| ChartNum | chart.py | by hand, now proved equal to the Lean text (id_chart) | by hand |
| ShellProfNum, FluxShellNumW | shell.py, chart.py | by hand | by hand |
| NumNl0 | nl0.py | by hand, now proved equal (id_nl0); arrangement of Lambda read | by hand |
| NumD1, NumD1L2 | nd1.py | parsed profiles; comparison structure by hand | by hand |
| QLinkL, QLinkOuter, launch | numu.py, rdx_numu.py | kernels proved equal (id_kernel); c2, c3, qD, Delta by hand | by hand |
| TipEncl, TipS, ArmEnd/Ramp/Core, GS2Cells/Sups, DProfFacts(C) | cert1.py | by hand, short | by hand |
| NumSpectral, ThetaCert, adjoints | theta.py, adj.py, TAKEOVER/THETA | replaced by the finite certificates of ThetaL | - |
| f3 | f3lean.py | parsed from F3Ex | parsed |
Literals: `litcheck.py` compares all of them with the Lean text. Domains and quantifiers are never compared: this is the largest remaining manual part (about 180 fields).
Proposal, in this order:
 (T1) field reader: extend `leanx.py` to structure fields of the shape `forall x in Icc a b, forall alpha, |alpha| <= A -> e1 <= C.n /\ ...` and `integral over a..b <= C.n` and let it return (domain, expression, direction, literal). A generic driver runs `bsup` / `tint` on it. Covers cert1, e02 drift, strip, NumEIW, NumEIT sups, ArmX, GS2, DProfFacts, ShellProfNum: about 110 fields. 400-600 lines of Python, 8-12 agent-hours [est].
 (T2) exact identities for the rest: each hand written expression is run on exact symbolic numbers and compared with the Lean text (`sym.py`; done for kernels, nl0, chart). Left: shell.py, nd1.py, c2/c3/Delta of numu.py: 4-8 agent-hours [est].
 (T3) alternative that also removes the reader from the trust list: a Lean `#eval`/meta program that prints every premise field after unfolding in a fixed prefix syntax, from the compiled statement itself. The Python side then needs only a parser of 100 lines. Same generic driver as T1. 8-15 agent-hours [est]. Recommended in place of the text reader if the generic driver is built anyway.

## 5. Hull defect: effect on step 4 (rerun with all S1 hulls enlarged by 1e-7, 3 times the defect; `scripts/hull_infl.py`, writes only in REDUX/out)
| program | stored | enlarged hulls | verdict |
|---|---|---|---|
| GS_boot (sup ku, sup u') | 5.390215e-4, 0.0409352 | 5.390216e-4, 0.0409352 | closes |
| GS_tau1 (sup ku, sup u') | 6.516907e-3, 0.0541816 | 6.519222e-3, 0.0541834 | closes |
| h1 at t_c = -0.9375, -0.3125, 0.3125 (sqrt Lambda) | 2.0078443e-9, 1.9931907e-9, 1.9789013e-9 | 2.0078453e-9, 1.9931917e-9, 1.9789022e-9 | Krawczyk closes, change 5e-7 relative, limit 2.285e-8 |
So the defect does not move any conclusion at the points tested. NOT rerun: the other 12 H1 points, `h1dt.py`, `win`, `clam`, v33 programs (same hull function; the change enters linearly at 1e-7). Recommended: put the widening into the next pinned rerun of step 4.

## 7. Lean status (new files, uncommitted, compiled one by one; guards = [propext, Classical.choice, Quot.sound])
| file | rc | lines | sha256 | guards |
|---|---|---|---|---|
| All.lean | 0 | 16 | ed9571a38516408f | 0 |
| CellsSplit.lean | 0 | 148 | 41246805e1f79c2a | 1 |
| ChiDeriv.lean | 0 | 46 | b4235beff91dab23 | 1 |
| Cubic.lean | 0 | 263 | 4c5ea43177ece2a6 | 1 |
| CubicCore.lean | 0 | 290 | 8693bc7ddf47d34f | 1 |
| Env.lean | 0 | 76 | 9fcd9bc758fcd07b | 1 |
| Envelope.lean | 0 | 170 | 6d103b50a4b0457a | 2 |
| Export.lean | 0 | 201 | 4941c5e1a88e70f0 | 0 |
| ExportRun.lean | 0 | 10 | 7d49df495ebc7ac8 | 0 |
| Fields.lean | 0 | 245 | c7f939daccd1839b | 3 |
| LamFields.lean | 0 | 246 | 64e4bd48999a32e1 | 3 |
| LamSmooth.lean | 0 | 199 | b4f24610a05c099c | 1 |
| Multi.lean | 0 | 145 | b42834f6e30cf935 | 1 |
| Quot.lean | 0 | 87 | 7c38e51a59a0b2de | 2 |
| StepFn.lean | 0 | 149 | 1762dd92991be95e | 2 |
| Taylor.lean | 0 | 89 | e2226fa41a927135 | 1 |
| WeightTail.lean | 0 | 83 | 976ebbf04c7bc9fc | 2 |
Only linter warnings (unused simp arguments) in Fields, LamSmooth, CubicCore. `All.lean` = aggregator without the exporter. Not reviewed, no lake build.
Finding 2 of the review: closed (cf: `CubicCore.cf_of_partials`, c3s: `Cubic.c3s_of_partials`, alin/cdr/mstrip/ra2/rb2/lin/off/sl as in section 2).
What remains open there: `cf_of_partials` takes ONE bound per monomial on the whole interval, e02.py certifies cell by cell and moves the excess to lower monomials; a cell version is needed before `cf` can be read off the program output.
