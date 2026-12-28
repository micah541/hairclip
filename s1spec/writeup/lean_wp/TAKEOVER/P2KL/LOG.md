# P2KL log (resumable). Lean directory lean/CWFlow/Hairclip/P2K/ (new files only)

## 0. What exists already
Hairclip/P2/Coer.lean (P2L1) proves the ABSTRACT lemma of P2KA/LEMMA.md: `coer_of_tables`: RicCert X r ph ph1 k c r0 K th M dM + LogWgt X r ph ph1 + Jet 3 X k + Jet 2 X v,
v(0)=0, v(X)=v'(X)=0  ==>  int Fint(w,w',w'';v) + int th w v''^2 + r0 int w v^2 <= K g(v)^2.   It is used here as it stands (imported, not edited).
What is missing, and is proved here: the concrete weight is a LogWgt; the concrete M (tables + explicit outer formula) gives a RicCert from finite cell premises.

## 1. Statements (fixed before coding)
- Weight (FORMS v2): H(x) = 9/40 x - 1/5 (x-2)+ + 3/40 (x-4)+ - 3/20 (x-6)+ + 3/40 (x-8)+ - 1/24 (x-10)+ - 21/160 (x-13)+ (node values 0, 9/20, 1/2, 7/10, 3/5, 13/20, 3/5, 5/32);
  phW x = -(H(min x 16) * (16/max x 16)); ph1W = right derivative; rW x = exp(1/2 int_0^x phW).  Theorem: LogWgt X rW phW ph1W for every X.
- Tables: 12 tables (P2K/T00..T11, integers/2^30), mix t A B = (1-t)A + tB, RTab format of ThetaL.
- Base: per slab i and slab coordinate s in [-1,1] (NOT tau: no rounding question of tau_0 + dt): k i s j x, c i s, X i s (= 1.9 ell).
- Pieces: list (slab, a, b, table, t64, be), s in [a/1024, b/1024], mixing t64/64, beta = be/2^40 (P2K/Pieces.lean).  That they cover [-1,1] for slabs 2..180 is PROVED in Lean.
- Matrix M on [0,35): table; on [35,X]: constants b1 = 64424509/2^30, b2 = -53687091/2^30, M_VV = -10x/35, 1/M_GG = 1/8 + al sqrt(35/x) + be (sqrt X - sqrt x), al from continuity at 35.
- Premise CoerCert = for every piece, every s in it:  (cells) for the 70 half-open cells [n/2,(n+1)/2): PSD of P2.Nm with r0 = 3/50, th = 1/20;
  (outer) X>35, c>=1/4, al>=0, and on [35,X]: |k|<=7/125, |x k3|<=3/1000, |k k2|<=1/100000, Q<=17/25, (137/20) x k^2 <= al sqrt35 + be x.
- Theorem coer_P2: CoerCert -> i in 2..180 -> s in [-1,1] -> Jet 3 X k -> Jet 2 X v -> v0=0, v(X)=v'(X)=0 -> form inequality, th = 1/20 on x<35, 1/2 on x>=35, r0=3/50, K=8.
  With v = zjet z z1 z2 u (z(X)=z'(X)=0): exactly the function of P2.form_cut_point.  Falsity check: k=0,c=1/4: outer inequality 0 <= be x ok; a-budget .1041-... >0.

## 2. Outer region: how 1.07 million tests disappear
The 4x4 inequality on [35,X] is reduced in Lean to ONE scalar inequality per x, linear in x and k^2: Schur complement in G: (r x k M_GG)^2/M_GG' = 2 C x k^2/(al sqrt35 + be x), C = 1024 w(16) <= .293
(w x^2 sqrt x is constant there); all other terms are bounded by universal constants (budget .08575 of N_aa at x=35 against 2*.293/(137/20) = .08555).

## 3. State (Dec 23, 20:20; superseded by section 4)
- Lean files compiled so far: Weight, Outer, Raw, T00-T11. Queue (compile/raw_<F>.log): Pieces, Defs, Glue, Main, All. Then: rerun cert_lean.py if Defs/Pieces/T changed (it records their sha256), check_defs.py, snap/, REPORT.md.
- cert_lean.py full run 1 and 2 (out/cert1.jsonl, cert2.jsonl): 179/179 slabs, 466 pieces, 97164 matrix tests, 1504434 scalar tests; smallest outer margin .01276 (relative, slab 67); max Q(35) .65841 (limit .68).
- negative tests: scripts/neg.sh, out/neg.log.

## 4. Final (Dec 24)
All 20 Lean files rc=0; cert_lean hashes = final files; check_defs, neg.sh passed; snap/ and REPORT.md written. Nothing running.

## 5. Items 1-3 after the lemma (Dec 24)
Files: P2K/Spline.lean (reflection, spline), P2K/Base.lean (SlabData, fixed), P2K/Plug.lean (RicCert at one time, fixed interval). Design: BASE_LINK.md. scripts/same_base.py: ok.
Requests (I do not edit other units' files):
- P2CERT / CERTS_v3: state every certificate for `D : ℕ → SlabData` (P2K/Base.lean), with ONE existential `BaseCert`; `thT := deriv` in time; add the fields `Mesh` and "20/19 * min l ≥ max l per slab". Any reader other than t6/base.py, mybase.py: run the test of same_base.py.
- P2L1: `At0.ric` is supplied by `P2K.ric_of_cert` (weight rW, phW, ph1W; r0 = 3/50, K = 8; reserve thW ≥ 1/20 by `thW_ge`, field th0). `WgtOK rW phW ph1W` = ⟨logWgt, rW_pos, wA_anti⟩.
  `BaseSlab.jet, jet6, meas6, bdd6, par0-4, refl, lpos, lampos` come from `SlabData.fixed` for every X; the time fields are unit T of BASE_LINK.md.

Final state (Dec 24, 12:56): Spline, Plug, Base, All rc=0 (compile/raw_*.log); snap/ has all P2K files with SHA256SUMS. Nothing running.
scripts/check_base.py (interval arithmetic at sample points, NOT a certificate): formula of Spline.lean `ec` (parsed from the file) with x, H, v transcribed from Base.lean against t6/base.py: slabs 2, 90, 180, s = -1, .3, 1, all elements, derivatives 0-4: 19710 values, max difference 7.2e-28; knots 3.0e-34.
Owed: unit T (time derivative of the base, 400-600 lines [est]); re-export of the polynomials as Lean-readable data; field 20/19 per slab; independent review; aggregator; lake build.
