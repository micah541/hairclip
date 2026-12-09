# GZ-H6 literal table

All rows [cert]. `arb` = python-flint arb value (upper/lower end); `RI` = exact outward rational interval with
the Lean-shaped bounds (tanAdd_bounds, atan A <= A, cos >= 1 - A^2/2, sin <= A, q^5000 >= y^5123, e^{6/5} >= 3.3201,
ln 1.5 >= 0.4054); every literal dominates the RI bound exactly (Fraction).

| name | Lean literal | dir | arb | RI bound | room vs arb | threshold | meaning / Lean target |
|---|---|---|---|---|---|---|---|
| AX_300 | `0.07357` | up | 0.0735677402851 | 0.0735678114225 | x1.000031 |  | axis angle, cone centre 300 ((H3) window [200,300]); low-end lemma (A3) |
| AX_490 | `0.1228` | up | 0.12277660017 | 0.122776914691 | x1.000191 |  | axis angle, far centre 490 ((H2f)); far 490 region, far-base low end |
| AX_640 | `0.1596` | up | 0.159524356322 | 0.159524715774 | x1.000474 |  | axis angle, far centres [490,640]; regime R1 targets |
| AX_700 | `0.1743` | up | 0.174230888084 | 0.174231264008 | x1.000397 |  | axis angle, far centres [640,700]; regime R2 lower-side existence |
| AX_cone | `0.09308` | up | 0.0930763394816 | 0.0930764195144 | x1.000039 |  | tan(axis angle) at t1, every cone centre y in [300,380] (U(alpha1,380) + sup|v|; (H3) to 379.6875, then (H2f) increment); Z4a: |f(t1,y)| <= AX_cone on [300,380] (replaces est 0.0928) |
| D1_1 | `0.142025` | up | 0.142023961666 | 0.142024830454 | x1.000007 |  | |r f_r| window rho=150; N3 |
| D1_2 | `0.148612` | up | 0.148610705259 | 0.148611574047 | x1.000009 |  | |r f_r| window rho=253/1.5; N3 |
| F0s | `0.0675761` | up | 0.0675759115158 | 0.0675760440899 | x1.000003 |  | sup|f| on the strip windows = U1(253) + S0; N3 |
| S0 | `0.0108035` | up | 0.01080332426 | 0.0108034568341 | x1.000016 |  | S0 = (B0/(wminExt l1) + 2 sqrt(B0 B1)/wminExt)^1/2; N3 |
| S1 | `0.0904424` | up | 0.0904415123573 | 0.0904423811452 | x1.000010 |  | S1; N3 |
| U1_225 | `0.050344` | up | 0.0503439872235 | 0.0503439872235 | x1.000000 |  | U(alpha1, 225); N3 |
| U1_253 | `0.0567726` | up | 0.0567725872557 | 0.0567725872557 | x1.000000 |  | U(alpha1, 253); N3 |
| cone_K2 | `0.07074` | up | 0.0707339953036 | 0.0707340380848 | x1.000085 | 0.18 | H6 closure output (restated, cone_K2); h6_numbers_v2 |
| cone_K3 | `0.07549` | up | 0.0754820754923 | 0.0754821938298 | x1.000105 | 0.18 | H6 closure output (restated, cone_K3); h6_numbers_v2 |
| cone_slope | `0.163` | up | 0.163 | 0.163 | x1.000000 | 0.25 | H6 closure output (restated, cone_slope); h6_numbers_v2 |
| far_K2 | `0.1315` | up | 0.131468203865 | 0.131468283379 | x1.000242 | 0.3 | H6 closure output (restated, far_K2); h6_numbers_v2 |
| far_K3 | `0.1662` | up | 0.166182496598 | 0.166183062194 | x1.000105 | 0.3 | H6 closure output (restated, far_K3); h6_numbers_v2 |
| far_slope | `0.08756` | up | 0.0875496502215 | 0.0875519705995 | x1.000118 | 0.25 | H6 closure output (restated, far_slope); h6_numbers_v2 |
| kS | `0.051` | up | 0.0509063058215 | 0.0509236913672 | x1.001841 | 0.18 | strip L_c|k| (1+sS^2)^{3/2} 50 D1/y0; ufineStrip2_of_ufine |
| k_cov | `0.0699285` | up | 0.0699284603097 | 0.0699284603097 | x1.000001 |  | closure ingredient; h6_numbers_v2 |
| kf_cov | `0.129972` | up | 0.129971013746 | 0.129971013746 | x1.000008 |  | closure ingredient; h6_numbers_v2 |
| nS | `0.0589` | up | 0.0587825772832 | 0.0588138394017 | x1.001998 | 0.18 | strip ||h_xxx||_L2 (zone3.py strip_part); ufineStrip2_of_ufine |
| sS | `0.163` | up | 0.16166910415 | 0.162377127282 | x1.008232 | 0.25 | strip slope, route B: tan(atan F0 + atan AX_cone); ufineStrip2_of_ufine |
| s_cov | `0.087552` | up | 0.0875496502215 | 0.0875519705995 | x1.000027 |  | closure ingredient; h6_numbers_v2 |
| wminExt | `0.715876` | down | 0.715877388876 | 0.715876352152 | x1.000002 |  | min W on [-ln(150/145), ln 1.5] (convexity of 1/W; e^{6/5} >= 3.3201); N2 wminExt |

N5 margin factors (exact): cone_K2: 0.07074 x 2.54 <= 0.18, cone_K3: 0.07549 x 2.38 <= 0.18, cone_slope: 0.163 x 1.53 <= 0.25, far_K2: 0.1315 x 2.28 <= 0.3, far_K3: 0.1662 x 1.8 <= 0.3, far_slope: 0.08756 x 2.85 <= 0.25

Decisions: {"R_lo": 145, "low_end_slope_on_253_300": "member route (cone-300 conclusion region; no Z1 needed)", "pieces": {"C300": "100", "C380": "85", "C490": "115", "F300": "100", "F380": "85", "FOWN": "232", "FSIDE": "120"}, "regime_split": "640", "route": "B (ray angle + t1 axis angle)", "side_offset": "145", "strip": "hand-off ray [R_lo+1, 252) inside present radius [R_lo, 253] (drift 1e-5)"}

@cert tags (numerics_table format):

    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_300/raw raw=0.07356774028513537 lit=0.07357 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_490/raw raw=0.12277660016968465 lit=0.1228 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_640/raw raw=0.15952435632155662 lit=0.1596 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_700/raw raw=0.1742308880837279 lit=0.1743 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/AX_cone/raw raw=0.09307633948160518 lit=0.09308 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/D1_1/raw raw=0.14202396166644046 lit=0.142025 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/D1_2/raw raw=0.14861070525947107 lit=0.148612 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/F0s/raw raw=0.06757591151576356 lit=0.0675761 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/S0/raw raw=0.010803324260034082 lit=0.0108035 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/S1/raw raw=0.09044151235725063 lit=0.0904424 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/U1_225/raw raw=0.050343987223491905 lit=0.050344 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/U1_253/raw raw=0.05677258725572947 lit=0.0567726 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/cone_K2/raw raw=0.07073399530362691 lit=0.07074 dir=up kind=a
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/cone_K3/raw raw=0.07548207549225201 lit=0.07549 dir=up kind=a
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/far_K2/raw raw=0.13146820386466385 lit=0.1315 dir=up kind=a
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/far_K3/raw raw=0.16618249659830375 lit=0.1662 dir=up kind=a
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/far_slope/raw raw=0.08754965022146638 lit=0.08756 dir=up kind=a
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/kS/raw raw=0.050906305821517506 lit=0.051 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/k_cov/raw raw=0.0699284603096559 lit=0.0699285 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/kf_cov/raw raw=0.12997101374620787 lit=0.129972 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/nS/raw raw=0.05878257728322017 lit=0.0589 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/sS/raw raw=0.16166910414954813 lit=0.163 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/s_cov/raw raw=0.08754965022146638 lit=0.087552 dir=up kind=c
    @cert file=s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json key=literals/wminExt/raw raw=0.7158773888763296 lit=0.715876 dir=down kind=c
