# INDEP_CHECK scope: independent interval checker for the numerical premises of `hairclip_blowupPi`

Statements are read from `lean/CWFlow/Hairclip/...` only (translator `scripts/leanx.py` where the text is executable). Objects: S1 from an own Taylor ODE integration with an own existence proof (`scripts/prof.py`), slow functions from `SDDef/`, `f3` from `F3Def/` with an own adjoint function F, weights and cutoffs from the Lean definitions (`scripts/base.py`). Verdicts: PASS = own certified enclosure implies the Lean clause; FAIL = own enclosure contradicts it; UNDECIDED = own enclosure too wide.

Ranking = consequence x weakness of the evidence existing before this check.

| rank | group (cert) | Lean location | what is computed | method | difficulty | run time (est.) |
|---|---|---|---|---|---|---|
| 1 | hCells CellsCert (3) | Cells/Statement, Tots, Table | sup of totS over 6-dim cells, 10 march cells + anchor | frozen sups, tangent planes, interval LDL^T (no point B&B) | medium | 25 min |
| 1 | hHJW HJWCertN (2) | HJWN/Defs | 4 shell facts, same functional | same | medium | 5 min |
| 2 | hNE NumEIW (2), hNET NumEIT (3) | EIS/NumW, NumT | sups and integrals of coefficient tables on [10.25,60] | Taylor forms in x, exact dependence on alpha, w boxes | medium | 30 min |
| 2 | hE02 E02Num: NumE0T, NumE0N, NumGard, NumE02T (3) | E02S/NumE0T, Gard, Hyp | the same on [0,34.25]; operator norms | Taylor forms; norms by explicit kernels | high | 1-2 h |
| 2 | hMod NumMod, hE0M NumModE0, hNl0 NumNl0 (2), hFF NumModFF (3) | ModM/ | Gram matrix, adjoint function f3, quadratic remainder kernels | Taylor forms; multivariate jets for NlPair | high (f3, NlPair) | 2 h |
| 3 | hSpec NumSpectral (2) | E02S/Spectral | coercivity (theta) of the linearized operator | needs an own operator proof | very high | not estimated |
| 3 | hND1 NumD1, hND2 NumD1L2 (3) | SAD1/NumD1, NumD1L2 | 77 + 68 suprema/integrals of explicit kernels | Taylor forms | medium, long | 1 h |
| 3 | hNumU NumUCanonOL (3) | LemmaU/QHDefs, PUQLinkL, QLinkOuter | kernels and sweeps in (x, lambda) | 2-variable B&B | high, long | 2-4 h |
| 4 | hGC GS2Cells, hGP GS2Sups, hN TipS, hTE TipEncl, hA/hR/hCore Arm* (1) | Glue/, M1Tip, SAD1/ChartTrue | profile and slow-function sups | Taylor forms | low | 2 min |
| 4 | hDP, hDPC DProfFacts(C) (1) | SA/Hyp, SAD1/ChartTrue | s-derivatives of the tail defect of psi3, h2 | Taylor forms, alpha polynomial | low | 5 min |
| 4 | hSP ShellProfNum, hSW FluxShellNum (3) | FluxM/Num, Flux3/ShellNum | shell [57,60] sups and integrals | Taylor forms | low-medium | 5 min |
| 4 | hCN ChartNum (1) | TipRay/ChartNum | chart defect polynomials (CE expressions) | leanx on TipRay/CE + Taylor forms | medium-high | 30 min |

Out of scope: Cert4 (step-4 hand-off), and the kernel-checked arithmetic (tableCheck, ModArith, eiC arithmetic).
