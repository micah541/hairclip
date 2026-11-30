#!/usr/bin/env python3
"""Generate NumbersCone.lean / NumbersFar.lean: certified rational atoms + polynomial certificate for Lemma O numbers.
Everything is exact Fractions; mpmath only proposes candidates (rounded OUTWARD and re-verified exactly here)."""
import sys
from fractions import Fraction as F
import mpmath as mp, sympy as sp
mp.mp.dps = 80
def Mp(x): return mp.mpf(x.numerator)/x.denominator
def up(x, d=9): return F(int(mp.ceil(x*10**d)), 10**d)
def lo(x, d=9): return F(int(mp.floor(x*10**d)), 10**d)
def fr(x):
    x = F(x); assert x >= 0
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℝ)"
S1 = F(15, 8); r = F(16, 17)**3; amin = F(16, 17)**2
CC1, CC2, CC3, CC4 = F(7, 2)*r, F(5, 2)*r, F(19), F(27, 2); A1, B1 = r, F(3)
u = sp.symbols('u')
def sp_(x): x = F(x); return sp.Rational(x.numerator, x.denominator)

def build(c, X, M, K2, K3, w, fs, Cs, need, tclaim, marginclaim, alt1, alt2):
    d = {}
    wE = X-1-2*w; Z = S1/wE; m = 2*wE
    lamu = up(mp.sqrt(2*Mp(X))); lamlo = lo(mp.sqrt(2*Mp(X)))
    assert lamlo*M >= K3
    kappa = 2*K3
    sku = up(mp.sqrt(Mp(kappa))); assert sku**2 >= kappa
    s3lo = lo(mp.sqrt(3)); assert s3lo**2 <= 3
    Z2u = 10/s3lo/wE**2
    q = 12*Z**2 + 4*Z2u
    s3u = up(mp.sqrt(3*Mp(Z)*Mp(kappa))); assert s3u**2 >= 3*Z*kappa
    s4u = up(mp.sqrt(Mp(sku))); assert s4u**2 >= sku
    nur = M + CC1*K2*(lamu*M) + 2*CC2*lamu*M**2 + CC3*K2**2*(lamu*M+kappa) + lamu*CC4*K2**4
    smu = up(mp.sqrt(Mp(m))); assert smu**2 >= m
    k2 = K2+M; p1 = F(1, 4)+M; rho0 = M*(1+CC2*K2)+B1*K2**3
    beta = 4*Z*k2*smu + lamu*A1*K2*k2 + 2*Z*A1*K2*p1*smu + lamu*CC2*K2*k2 + 2*Z*p1*CC2*K2*smu
    gamma = 2*(Z**2+Z2u)*p1*smu*kappa + 2*X*k2*rho0 + 2*Z*p1*rho0*m
    Lr = up(Mp(beta**2/(2*amin) + 2*gamma)); assert Lr >= beta**2/(2*amin)+2*gamma
    sL = up(mp.sqrt(Mp(Lr))); assert sL**2 >= Lr
    y4 = up((Mp(Lr)*Mp(Cs))**F(1, 4) if False else mp.root(Mp(Lr)*Mp(Cs), 4)); assert y4**4 >= Lr*Cs
    zr = S1/w; er = 2+2*w
    Ycr = 2*zr*sL + y4
    sC = up(mp.sqrt(Mp(Cs))); assert sC**2 >= Cs
    A1v = sL*(Ycr+zr*sL); B1v = Lr/er + 2*sL*Ycr
    A2v = Ycr*(sC+zr*Ycr); B2v = Ycr**2/er + 2*Ycr*sC
    assert (alt1 == 'left') == (A1v <= B1v) and (alt2 == 'left') == (A2v <= B2v), (A1v, B1v, A2v, B2v)
    c1 = up(mp.sqrt(Mp(A1v if alt1 == 'left' else B1v)), 6); c2 = up(mp.sqrt(Mp(A2v if alt2 == 'left' else B2v)), 6)
    assert c1**2 >= (A1v if alt1 == 'left' else B1v) and c2**2 >= (A2v if alt2 == 'left' else B2v)
    fM = fs*M
    ts = [ (fM/c1)**2, (fM/c2)**2, 2*fM**2/Cs ]
    tmin = min(ts)
    assert tclaim <= tmin, (float(tmin), float(tclaim))
    assert marginclaim*need <= tmin, (float(tmin/need))
    # polynomial certificate
    Zs, qs, ks, sks, s3s, s4s, ns, K2s = map(sp_, (Z, q, kappa, sku, s3u, s4u, nur, K2))
    Yb = 2*Zs*ks + sks*u**2; om = ks*sks*(s3s + s4s*u); nub = ns + sp_(CC1)*K2s*Yb + 2*sp_(CC2)*om
    lin = 8*Zs*Yb + qs*ks
    f = sp.expand(-sp_(amin)*u**8 + lin*u**4 + (u**4 + lin)*nub)
    g = sp.lambdify(u, f, 'mpmath')
    grid = max((g(mp.mpf(i)/200), mp.mpf(i)/200) for i in range(0, 4000))
    ust = mp.findroot(lambda x: mp.diff(g, x), grid[1])
    maxf2 = 2*g(ust)
    assert maxf2 < Mp(Cs), (maxf2, Cs)
    for dg in (12, 14, 16):
        us = up(ust, dg)
        usr = sp_(us)
        Q, R = sp.div(sp.Poly(sp_(Cs)/2 - f, u), sp.Poly((u-usr)**2, u))
        qc = Q.all_coeffs()[::-1]; rc = R.all_coeffs()[::-1]
        rc = rc + [0]*(2-len(rc))
        if all(x >= 0 for x in qc) and rc[0] >= 0 and rc[1] >= 0: break
    else:
        raise Exception(f"no certificate {qc} {rc}")
    assert len(qc) == 7
    d.update(locals()); return d

def lean(c, d):
    X, M, K2, K3, w, fs, Cs = d['X'], d['M'], d['K2'], d['K3'], d['w'], d['fs'], d['Cs']
    P = f"{c}P"
    def sp2f(x): return F(int(x.p), int(x.q))
    L = []
    a = L.append
    a(f"def {P} : Params := ⟨{fr(X)}, {fr(M)}, {fr(K2)}, {fr(K3)}, {fr(w)}⟩\n")
    a(f"lemma {c}_Xe : {P}.X = {fr(X)} := rfl\nlemma {c}_Me : {P}.M = {fr(M)} := rfl\nlemma {c}_K2e : {P}.K2 = {fr(K2)} := rfl\nlemma {c}_K3e : {P}.K3 = {fr(K3)} := rfl\nlemma {c}_we : {P}.w = {fr(w)} := rfl\n")
    a(f"lemma {c}_adm : {P}.Admissible := by unfold Params.Admissible {P}; norm_num\n")
    a(f"lemma {c}_M : 0 ≤ {P}.M := by norm_num [{P}]\n")
    a(f"lemma {c}_K2 : 0 ≤ {P}.K2 := by norm_num [{P}]\n")
    a(f"lemma {c}_wE : wE {P}.X {P}.w = {fr(d['wE'])} := by norm_num [{P}, wE]\n")
    a(f"lemma {c}_lam_le : {P}.lam ≤ {fr(d['lamu'])} := by\n  unfold Params.lam\n  exact sqrt_le_of_sq (by norm_num) (by norm_num [{P}])\n")
    a(f"lemma {c}_lam_ge : {fr(d['lamlo'])} ≤ {P}.lam := by\n  unfold Params.lam\n  exact le_sqrt_of_sq (by norm_num) (by norm_num [{P}])\n")
    a(f"""lemma {c}_kappa : {P}.kappa = {fr(d['kappa'])} := by
  have h1 := mul_le_mul_of_nonneg_right {c}_lam_ge {c}_M
  have h : {P}.K3 ≤ {P}.lam * {P}.M := by
    have h2 : {P}.K3 ≤ {fr(d['lamlo'])} * {P}.M := by norm_num [{P}]
    exact h2.trans h1
  unfold Params.kappa
  rw [min_eq_right h]
  norm_num [{P}]
""")
    a(f"lemma {c}_Z : {P}.Z = {fr(d['Z'])} := by\n  unfold Params.Z S1\n  rw [{c}_wE]\n  norm_num\n")
    a(f"lemma {c}_m : {P}.m = {fr(d['m'])} := by\n  unfold Params.m\n  rw [{c}_wE]\n  norm_num\n")
    a(f"""lemma {c}_Z2 : {P}.Z2 ≤ {fr(d['Z2u'])} := by
  unfold Params.Z2 S2
  rw [{c}_wE]
  have h : {fr(d['s3lo'])} ≤ √3 := le_sqrt_of_sq (by norm_num) (by norm_num)
  have h2 : 10 / √3 / {fr(d['wE'])} ^ 2 ≤ 10 / {fr(d['s3lo'])} / {fr(d['wE'])} ^ 2 := by gcongr
  refine h2.trans (le_of_eq (by norm_num))
""")
    a(f"""lemma {c}_q : {P}.q ≤ {fr(d['q'])} := by
  have h := {c}_Z2
  unfold Params.q
  rw [{c}_Z]
  norm_num
  linarith
""")
    a(f"lemma {c}_sk : √{P}.kappa ≤ {fr(d['sku'])} := by\n  rw [{c}_kappa]\n  exact sqrt_le_of_sq (by norm_num) (by norm_num)\n")
    a(f"lemma {c}_s3 : √(3 * {P}.Z * {P}.kappa) ≤ {fr(d['s3u'])} := by\n  rw [{c}_Z, {c}_kappa]\n  exact sqrt_le_of_sq (by norm_num) (by norm_num)\n")
    a(f"lemma {c}_s4 : √(√{P}.kappa) ≤ {fr(d['s4u'])} :=\n  sqrt_le_of_sq (by norm_num) ({c}_sk.trans (by norm_num))\n")
    a(f"lemma {c}_sm : √{fr(d['m'])} ≤ {fr(d['smu'])} := sqrt_le_of_sq (by norm_num) (by norm_num)\n")
    a(f"""lemma {c}_nu0 : {P}.nu0 ≤ {fr(d['nur'])} := by
  have h := {c}_lam_le
  unfold Params.nu0
  rw [{c}_kappa]
  generalize {P}.lam = l at h ⊢
  simp only [{c}_Xe, {c}_Me, {c}_K2e, {c}_K3e, {c}_we, CC1, CC2, CC3, CC4, rr]
  norm_num
  linarith
""")
    a(f"""lemma {c}_beta : {P}.beta1 ≤ {fr(d['beta'])} := by
  have h := {c}_lam_le
  have h2 := {c}_sm
  unfold Params.beta1 Params.k2 Params.p1
  rw [{c}_Z, {c}_m]
  generalize {P}.lam = l at h ⊢
  generalize √{fr(d['m'])} = s at h2 ⊢
  simp only [{c}_Xe, {c}_Me, {c}_K2e, {c}_K3e, {c}_we, A1, CC2, rr]
  norm_num
  linarith
""")
    a(f"""lemma {c}_beta0 : 0 ≤ {P}.beta1 := by
  have hl : 0 ≤ {P}.lam := Real.sqrt_nonneg _
  unfold Params.beta1 Params.k2 Params.p1
  rw [{c}_Z, {c}_m]
  simp only [{c}_Xe, {c}_Me, {c}_K2e, {c}_K3e, {c}_we, A1, CC2, rr]
  norm_num
  positivity
""")
    a(f"""lemma {c}_gamma : {P}.gamma1 ≤ {fr(d['gamma'])} := by
  have h2 := {c}_sm
  have h3 := mul_le_mul {c}_Z2 h2 (Real.sqrt_nonneg _) (by norm_num)
  unfold Params.gamma1 Params.k2 Params.p1 Params.rho0
  rw [{c}_Z, {c}_m, {c}_kappa]
  generalize √{fr(d['m'])} = s at h2 h3 ⊢
  generalize {P}.Z2 = z2 at h3 ⊢
  simp only [{c}_Xe, {c}_Me, {c}_K2e, {c}_K3e, {c}_we, CC2, B1, rr]
  norm_num
  norm_num at h3
  nlinarith
""")
    a(f"""lemma {c}_gamma_pos : 0 < {P}.gamma1 := by
  have hz := Z2_nonneg {P} {c}_adm
  unfold Params.gamma1 Params.k2 Params.p1 Params.rho0
  rw [{c}_Z, {c}_m, {c}_kappa]
  simp only [{c}_Xe, {c}_Me, {c}_K2e, {c}_K3e, {c}_we, CC2, B1, rr]
  norm_num
  positivity
""")
    a(f"""lemma {c}_Lam1_le : {P}.Lam1 ≤ {fr(d['Lr'])} :=
  (Lam1_le {P} {fr(d['beta'])} {fr(d['gamma'])} {c}_beta0 {c}_beta {c}_gamma).trans (by norm_num [aMin])

lemma {c}_Lam1_pos : 0 < {P}.Lam1 := Lam1_pos {P} {c}_gamma_pos
""")
    a(f"lemma {c}_Zq : {P}.Zq = {fr(d['zr'])} := by\n  unfold Params.Zq S1\n  norm_num [{P}]\n")
    a(f"lemma {c}_ell : {P}.ell = {fr(d['er'])} := by\n  unfold Params.ell\n  norm_num [{P}]\n")
    # polynomial
    qc = d['qc']; rc = d['rc']; us = d['us']
    qexpr = " + ".join(f"{fr(sp2f(x))} * u ^ {i}" for i, x in enumerate(qc))
    a(f"""lemma {c}_poly (u : ℝ) (hu : 0 ≤ u) :
    fAbs {fr(d['Z'])} {fr(d['q'])} {fr(d['kappa'])} {fr(d['sku'])} {fr(d['s3u'])} {fr(d['s4u'])} {fr(d['nur'])} {fr(d['K2'])} u
      ≤ {fr(Cs)} / 2 := by
  have key : {fr(Cs)} / 2 - fAbs {fr(d['Z'])} {fr(d['q'])} {fr(d['kappa'])} {fr(d['sku'])} {fr(d['s3u'])} {fr(d['s4u'])} {fr(d['nur'])} {fr(d['K2'])} u
      = (u - {fr(us)}) ^ 2 * ({qexpr}) + ({fr(sp2f(rc[0]))} + {fr(sp2f(rc[1]))} * u) := by
    unfold fAbs aMin CC1 CC2 rr
    ring
  have hpos : 0 ≤ (u - {fr(us)}) ^ 2 * ({qexpr}) + ({fr(sp2f(rc[0]))} + {fr(sp2f(rc[1]))} * u) := by positivity
  linarith
""")
    a(f"""theorem {c}_CsBound : {P}.CsBound {fr(Cs)} :=
  csBound_of {P} {c}_adm {c}_M {c}_K2 {fr(Cs)} {fr(d['Z'])} {fr(d['q'])} {fr(d['kappa'])} {fr(d['sku'])} {fr(d['s3u'])} {fr(d['s4u'])} {fr(d['nur'])} {fr(d['K2'])}
    ({c}_Z.le) {c}_q ({c}_kappa.le) {c}_sk {c}_s3 {c}_s4 {c}_nu0 (by norm_num [{P}]) {c}_poly
""")
    # Y_c, C1, C2
    a(f"""lemma {c}_Yc : {P}.Yc {fr(Cs)} ≤ {fr(d['Ycr'])} := by
  have h := Yc_le {P} {fr(Cs)} {fr(d['Lr'])} {fr(d['sL'])} {fr(d['y4'])} {fr(d['zr'])} {c}_Lam1_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ({c}_Zq.le) (Zq_pos {P} {c}_adm).le {c}_Lam1_pos.le
  exact h.trans (le_of_eq (by norm_num))
""")
    c1s = fr(d['c1']); c2s = fr(d['c2'])
    pre = f"{fr(Cs)} {fr(d['Ycr'])}"
    if d['alt1'] == 'left':
        a(f"""theorem {c}_C1 : {P}.C1 {fr(Cs)} ≤ {c1s} :=
  C1_le_left {P} {pre.split()[0]+' '+pre.split(' ',1)[1] if False else fr(Cs)} {fr(d['Ycr'])} {fr(d['sL'])} {fr(d['zr'])} {c1s} (by norm_num) (by norm_num) (by norm_num)
    ({c}_Lam1_le.trans (by norm_num)) {c}_Yc (Yc_pos {P} {c}_adm _ {c}_Lam1_pos).le (Zq_pos {P} {c}_adm).le {c}_Zq.le (by norm_num)
""")
    else:
        a(f"""theorem {c}_C1 : {P}.C1 {fr(Cs)} ≤ {c1s} :=
  C1_le_right {P} {fr(Cs)} {fr(d['Ycr'])} {fr(d['sL'])} {fr(d['er'])} {fr(d['Lr'])} {c1s} (by norm_num) (by norm_num) (by norm_num)
    {c}_Lam1_le (by norm_num) ({c}_ell.ge) {c}_Yc (Yc_pos {P} {c}_adm _ {c}_Lam1_pos).le {c}_Lam1_pos.le (by norm_num)
""")
    if d['alt2'] == 'left':
        a(f"""theorem {c}_C2 : {P}.C2 {fr(Cs)} ≤ {c2s} :=
  C2_le_left {P} {fr(Cs)} {fr(d['Ycr'])} {fr(d['sC'])} {fr(d['zr'])} {c2s} (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) {c}_Yc (Yc_pos {P} {c}_adm _ {c}_Lam1_pos).le (Zq_pos {P} {c}_adm).le {c}_Zq.le (by norm_num)
""")
    else:
        a(f"""theorem {c}_C2 : {P}.C2 {fr(Cs)} ≤ {c2s} :=
  C2_le_right {P} {fr(Cs)} {fr(d['Ycr'])} {fr(d['sC'])} {fr(d['er'])} {c2s} (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ({c}_ell.ge) {c}_Yc (Yc_pos {P} {c}_adm _ {c}_Lam1_pos).le (by norm_num)
""")
    a(f"theorem {c}_C3 : {P}.C3 {fr(Cs)} ≤ {fr(Cs)} := le_rfl\n")
    a(f"theorem {c}_C1_pos : 0 < {P}.C1 {fr(Cs)} := C1_pos {P} {c}_adm _ {c}_Lam1_pos\n")
    a(f"theorem {c}_C2_pos : 0 < {P}.C2 {fr(Cs)} := C2_pos {P} {c}_adm _ {c}_Lam1_pos (by norm_num)\n")
    fsr = fr(fs)
    a(f"""theorem {c}_tstar_floor :
    min (({fsr} * {fr(M)} / {c1s}) ^ 2) (min (({fsr} * {fr(M)} / {c2s}) ^ 2) (2 * ({fsr} * {fr(M)}) ^ 2 / {fr(Cs)}))
      ≤ {P}.tstar {fsr} {fr(Cs)} := by
  have h := tstar_ge {P} {fsr} {fr(Cs)} {c1s} {c2s} {fr(Cs)} (by norm_num [{P}]) {c}_C1_pos {c}_C1 {c}_C2_pos {c}_C2 (by norm_num) le_rfl
  simpa [{P}] using h

theorem {c}_tstar : {fr(d['tclaim'])} ≤ {P}.tstar {fsr} {fr(Cs)} := by
  refine le_trans ?_ {c}_tstar_floor
  refine le_min ?_ (le_min ?_ ?_) <;> norm_num

theorem {c}_margin : {fr(d['marginclaim'])} * {fr(d['need'])} ≤ {P}.tstar {fsr} {fr(Cs)} := by
  refine le_trans ?_ {c}_tstar_floor
  refine le_min ?_ (le_min ?_ ?_) <;> norm_num
""")
    return "\n".join(L)

def header(imports="import CWFlow.Hairclip.LemmaO.NumbersCore", title="", doc=""):
    return f"""{imports}

/-!
# Lemma O numbers: {title} (WP-5)

{doc}
Generated by `writeup/lean_wp/WP5/tools/gen.py` (certified rational atoms, exact certificate); kernel-checked, no `native_decide`.
-/

set_option linter.unusedSimpArgs false

noncomputable section

namespace CWFlow.Hairclip.LemmaO

open Real

"""
CASES = {
 'cone': dict(X=F(3), M=F(3, 25), K2=F(9, 50), K3=F(9, 50), w=F(271, 1000), fs=F(1, 2), Cs=F(357351, 100), need=F(16001, 10**11),
              tclaim=F(3683, 10**10), marginclaim=F(23, 10), alt1='left', alt2='right'),
 'far': dict(X=F(2), M=F(3, 20), K2=F(3, 10), K3=F(3, 10), w=F(17, 125), fs=F(1), Cs=F(134945), need=F(6134, 10**12),
              tclaim=F(95108, 10**12), marginclaim=F(155, 10), alt1='left', alt2='right'),
}
if __name__ == '__main__':
    which = sys.argv[1]
    d = build(which, **CASES[which])
    import json
    print({k: str(v) for k, v in d.items() if k in ('c1', 'c2', 'Lr', 'sL', 'y4', 'Ycr', 'tmin', 'us', 'maxf2')}, file=sys.stderr)
    print('Q', [float(sp.Rational(x)) for x in d['qc']], 'R', [float(sp.Rational(x)) for x in d['rc']], file=sys.stderr)
    d['us'] = F(int(d['us'].numerator), int(d['us'].denominator))
    d['usr'] = None
    name = {'cone': 'Cone', 'far': 'Far'}[which]
    doc = f"Case `{which}`: `X = {d['X']}`, `M = {d['M']}`, `K₂ = K₃ = {d['K2']}`, `w = {d['w']}`, slack factor `{d['fs']}`, `C_*`-candidate `{d['Cs']}`."
    open(sys.argv[2], 'w').write(header(title=name, doc=doc) + lean(which, d) + "\nend CWFlow.Hairclip.LemmaO\n")
