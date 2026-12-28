# R_P2CERT log
Thu Dec 24 12:54:15 PST 2026: started; read CERTS_v3, BASE, REPORT.
- Read all P2CERT scripts, chain.py, prof.py, s1facts.py, tp.py, base.py. Notes to follow up:
  * tp.tsup_sub: `elif not (v<=best): best=max(best,v.upper())` drops NaN; tp.addrad: `if R != 0` drops a NaN radius -> test by guarded rerun.
  * c4a.py default Kp=16 (CERTS says K'=10): see which was run.
  * C3 zone, C1 formulas read: signs ok so far.
- F(minor): c4a.py uses w(l)<=6e-8 "l>=444"; true w(444)=7.05e-8, w(460.3)=6.44e-8 -> false for slabs 2,3 (harmless: L*delta ~1e-29).
- F(record): c4_boot.json has no field kslack although c4.py writes it: output older than script (07:55 vs 07:56). rerun to compare.
- c1.py zone fields e1,e2,H_m,K3,kz vs Zone0/hhOf/LamD: formulas agree by reading. next: ComCoef, Far0, LamNum.
- [test nan.py] python-flint: nan!=0 False, nan>x False, arb.max(nan)=nan (good), python max(1,nan)=1 (silently drops), ball(+-inf)!=0 False. So tp.addrad(c,nan) drops the radius; tp.tsup_sub drops NaN cells. Need guarded reruns.
- Lean P2 (Dec 24 12:5x) read: Cert0, Cert4, SupCert, Maj.OK, SlabCert, JointCert (l = l' EXACT), p2_bounds.
- own base reader scripts/mybase.py (own Radau nodes, basis, no rep/base import) + own13.py: agrees. C3 slab3 s=-1: 4.57411530e-14,1.22331148e-14,2.58171536e-8 (theirs 4.574342,1.223312,2.581716); slab 2 tau_a 4.56862357e-14,1.22387744e-14,2.58308713e-8 (4.568624,1.223878,2.583088).
  C1 norms slab180 s=1: xk 1.88103583, kw 1.74744594, qR 3.44458906 (theirs 3.515120, weight sup on cells), slab 174 qR 3.26097903 (theirs 3.530950). OK <= need.
- F(record/wrong label): C1(1) "certified largest values" are only centre values of accepted boxes: K1 true >= 10.3105922 (slab 2 tau_a, x=831.94) > 10.3026; K3 >= 387.710633 > 387.70. Need 10.4/392 fine. Maxima of K1,K2 are interior (x~1.81l), not at 1.9 l.
- F(latent NaN): c1.py lk clause: failing NaN box -> v nan -> not recorded -> passes. own value l|k| = 19.2379 ok.
- sweeps running: out/sweep_c3.txt, out/sweep_c1n.txt
- read cert_lean.py, P2K/Defs (final), c4a, c1j. Trap: c4a.py default K'=16, certified run used --Kp 10.
- next: P2KA/scripts/cert.py + P2KL/scripts/outq.py; own coercivity check scripts/owncoer.py
- OWN: C2 pointwise 212496 points on all 466 pieces, bad 0, smallest pivot 4.94e-4 (slab 80 s=1024/1024 x=5.6149), out/coer_points.txt. C5: I=7.48675078115880e-6, lam min 6.49201898851e-5, l and lnlam midpoints EXACTLY equal at joints (JointCert.l ok). C4(2) total 1.88940411e10 (+1e8), exact.
- Lean Arith4 (current) needs other constants (g1..g4,qJ,Kf,Ks): with own pointwise sups Kf ~3.1e9 at Ks=4 [est], so Phi4 must be ~6e-15, not 3.3e-15; feasible. Not certified by anybody.
- guard.py reruns (tp patched, NaN refused): c3 slabs 2,3,180 finite; c5,c7 running.
- NEXT: chain.py.
- chain.py validated by reading; ownchain.py (Picard series, h=1/12, N=28): radii k0 5.55e-16, p0 3.63e-15 (theirs 5.42e-16, 3.54e-15), then 2.7e-21; centres agree with final k0,p0.
- Dec 24 later: resumed after limit. P2T/Cert.lean now has the amended h3 (bM3, c3, n3): matches c6ray amended clause by reading. Running guard c1 (2,3,180), then sweep rest.
- sweep done (537 rows, maxima all under needs); guard c1 same 2,3,180 finite; own6 (out/own6.txt): lam1 L 6.49198719604e-5, h3 j=3 base (6.518e-4+1.094e-3)^2=3.05e-6 vs their upper 4.08e-6. Author has since added NaN guards (common.py 12:59, scripts/pre_nan, out/guard). NEXT: compare guard outputs, interval coercivity cell, C0 ratio, lean_link.py, REVIEW.
- REVIEW.md written
- 1/(w sg^2) sup 140.797. DONE, handing back.
