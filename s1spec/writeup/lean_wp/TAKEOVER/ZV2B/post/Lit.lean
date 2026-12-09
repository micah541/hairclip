import CWFlow.Hairclip.Defs2Far

/-!
# Zone III v2: the certified literals of gate GZ-H6

Every literal below is copied from `s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/LITERAL_TABLE.json`
(source `gz_h6.json`, sha256 `74add6ec…`), with its certificate tag verbatim. `dir=up` literals are upper bounds of the
certified quantity, `dir=down` lower bounds. The decisions of GZ-H6 (`R_lo = 145`, route B, piece lengths
cone `100 / 85 / 115`, far `100 / 85 / 232 / 120 (×2)`, side offset `±145`, regime split `640`) are recorded in the
constants of this file.

`Bf` is `B̂^fine` of the re-tune stage (the same literals and tag as `LemmaU.Bfine`; copied here so that the v2 files
do not import the do-not-use module `LemmaU/Closure`).
-/

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

/-! ### Decisions of GZ-H6 -/

/-- `R_lo = 145`: the strip is the hand-off ray coordinate `[R_lo + 1, 252) = [146, 252)`, inside the present-radius
U-fine coverage `[R_lo, 253]`. -/
def Rlo : ℝ := 145
/-- Piece lengths (`x_c`-measure, units `λ₁`) of the cone `K₃` sum: members 300, 380 and far 490. -/
def lenC300 : ℝ := 100
/-- See `lenC300`. -/
def lenC380 : ℝ := 85
/-- See `lenC300`. -/
def lenC490 : ℝ := 115
/-- Piece lengths of the far `K₃` sum: cone 300, cone 380, own member, each of the two side members. -/
def lenF300 : ℝ := 100
/-- See `lenF300`. -/
def lenF380 : ℝ := 85
/-- See `lenF300`. -/
def lenFown : ℝ := 232
/-- See `lenF300`. -/
def lenFside : ℝ := 120
/-- The side-member offset `±145λ₁` along the axis of a far cylinder. -/
def sideOff : ℝ := 145
/-- Regime split of the far covering: centres below ray `640` use cone 300, cone 380 and far 490. -/
def ySplit : ℝ := 640
/-- End-face drift constants of `H6/EndFace.lean` §4 (angle `1.6·10⁻⁵` rad, curvature `8·10⁻⁵`). -/
def dAng : ℝ := 1.6e-5
/-- See `dAng`. -/
def dCurv : ℝ := 8e-5

/-! ### `B̂^fine` -/

/-- Certified `B̂^fine` (per-cell maxima, re-tune bhat101).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.ufine.{0,1,2} raw=(4.8716452883806515617e-6,0.00026261304598309062738,0.025819965621368158593) lit=(4.87165e-6,2.62614e-4,0.02582) dir=up kind=c -/
def Bf : ℕ → ℝ
  | 0 => 4.87165e-6
  | 1 => 2.62614e-4
  | _ => 0.02582

/-! ### GZ-H6 literals -/

/-- axis angle, cone centre 300 ((H3) window [200,300]) (`AX_300`; Lean target: low-end lemma (A3)).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_300/raw raw=0.07356774028513537 lit=0.07357 dir=up kind=c -/
def AX300 : ℝ := 0.07357

/-- axis angle, far centre 490 ((H2f)) (`AX_490`; Lean target: far 490 region, far-base low end).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_490/raw raw=0.12277660016968465 lit=0.1228 dir=up kind=c -/
def AX490 : ℝ := 0.1228

/-- axis angle, far centres [490,640] (`AX_640`; Lean target: regime R1 targets).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_640/raw raw=0.15952435632155662 lit=0.1596 dir=up kind=c -/
def AX640 : ℝ := 0.1596

/-- axis angle, far centres [640,700] (`AX_700`; Lean target: regime R2 lower-side existence).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_700/raw raw=0.1742308880837279 lit=0.1743 dir=up kind=c -/
def AX700 : ℝ := 0.1743

/-- tan(axis angle) at t1, every cone centre y in [300,380] (U(alpha1,380) + sup|v|; (H3) to 379.6875, then (H2f) increment) (`AX_cone`; Lean target: Z4a: |f(t1,y)| <= AX_cone on [300,380] (replaces est 0.0928)).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_cone/raw raw=0.09307633948160518 lit=0.09308 dir=up kind=c -/
def AXcone : ℝ := 0.09308

/-- |r f_r| window rho=150 (`D1_1`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/D1_1/raw raw=0.14202396166644046 lit=0.142025 dir=up kind=c -/
def D1w1 : ℝ := 0.142025

/-- |r f_r| window rho=253/1.5 (`D1_2`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/D1_2/raw raw=0.14861070525947107 lit=0.148612 dir=up kind=c -/
def D1w2 : ℝ := 0.148612

/-- sup|f| on the strip windows = U1(253) + S0 (`F0s`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/F0s/raw raw=0.06757591151576356 lit=0.0675761 dir=up kind=c -/
def F0s : ℝ := 0.0675761

/-- S0 = (B0/(wminExt l1) + 2 sqrt(B0 B1)/wminExt)^1/2 (`S0`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/S0/raw raw=0.010803324260034082 lit=0.0108035 dir=up kind=c -/
def S0s : ℝ := 0.0108035

/-- S1 (`S1`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/S1/raw raw=0.09044151235725063 lit=0.0904424 dir=up kind=c -/
def S1s : ℝ := 0.0904424

/-- U(alpha1, 225) (`U1_225`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/U1_225/raw raw=0.050343987223491905 lit=0.050344 dir=up kind=c -/
def U225 : ℝ := 0.050344

/-- U(alpha1, 253) (`U1_253`; Lean target: N3).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/U1_253/raw raw=0.05677258725572947 lit=0.0567726 dir=up kind=c -/
def U253 : ℝ := 0.0567726

/-- H6 closure output (restated, cone_K2) (`cone_K2`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/cone_K2/raw raw=0.07073399530362691 lit=0.07074 dir=up kind=a -/
def coneK2Lit : ℝ := 0.07074

/-- H6 closure output (restated, cone_K3) (`cone_K3`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/cone_K3/raw raw=0.07548207549225201 lit=0.07549 dir=up kind=a -/
def coneK3Lit : ℝ := 0.07549

/-- H6 closure output (restated, cone_slope) (`cone_slope`; Lean target: h6_numbers_v2).
None -/
def coneSlopeLit : ℝ := 0.163

/-- H6 closure output (restated, far_K2) (`far_K2`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/far_K2/raw raw=0.13146820386466385 lit=0.1315 dir=up kind=a -/
def farK2Lit : ℝ := 0.1315

/-- H6 closure output (restated, far_K3) (`far_K3`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/far_K3/raw raw=0.16618249659830375 lit=0.1662 dir=up kind=a -/
def farK3Lit : ℝ := 0.1662

/-- H6 closure output (restated, far_slope) (`far_slope`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/far_slope/raw raw=0.08754965022146638 lit=0.08756 dir=up kind=a -/
def farSlopeLit : ℝ := 0.08756

/-- strip L_c|k| (1+sS^2)^{3/2} 50 D1/y0 (`kS`; Lean target: ufineStrip2_of_ufine).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/kS/raw raw=0.050906305821517506 lit=0.051 dir=up kind=c -/
def kSLit : ℝ := 0.051

/-- closure ingredient (`k_cov`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/k_cov/raw raw=0.0699284603096559 lit=0.0699285 dir=up kind=c -/
def kCovLit : ℝ := 0.0699285

/-- closure ingredient (`kf_cov`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/kf_cov/raw raw=0.12997101374620787 lit=0.129972 dir=up kind=c -/
def kfCovLit : ℝ := 0.129972

/-- strip ||h_xxx||_L2 (zone3.py strip_part) (`nS`; Lean target: ufineStrip2_of_ufine).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/nS/raw raw=0.05878257728322017 lit=0.0589 dir=up kind=c -/
def nSLit : ℝ := 0.0589

/-- strip slope, route B: tan(atan F0 + atan AX_cone) (`sS`; Lean target: ufineStrip2_of_ufine).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/sS/raw raw=0.16166910414954813 lit=0.163 dir=up kind=c -/
def sSLit : ℝ := 0.163

/-- closure ingredient (`s_cov`; Lean target: h6_numbers_v2).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/s_cov/raw raw=0.08754965022146638 lit=0.087552 dir=up kind=c -/
def sCovLit : ℝ := 0.087552

/-- min W on [-ln(150/145), ln 1.5] (convexity of 1/W; e^{6/5} >= 3.3201) (`wminExt`; Lean target: N2 wminExt).
@cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/wminExt/raw raw=0.7158773888763296 lit=0.715876 dir=down kind=c -/
def wminExt : ℝ := 0.715876

end CWFlow.Hairclip.Zone3V2
