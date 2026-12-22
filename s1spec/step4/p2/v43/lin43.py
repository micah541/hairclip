"""v43 lin43.py: certified (arb, outward) per-slab constants of the linear and residual terms that t7/closure_cert.py, t7/merge.py and
p2/ycomp.py leave out (P2_REPAIR.tex, Lemma L).  For x in [0, ell~], Lambda = Lambda_e, |e(x)| <= c_e(x) Lambda^(1/2) (T7 Lemma 4b (i),(iv)):
  G1      (int_strip rho c0s^2 c_e^2)^(1/2),  c0s = |chi''''| + k^2|chi''| + |b1 chi'|          -> ||[L,chi]-part in e||_rho <= G1 sqrt(Lambda)
  q0..q3  sup|phi^_j| (int rho c0s c_e, (int rho^2 c_m^2/W)^(1/2)), c1 = 4|chi'''| + 2k^2|chi'|, c2 = 6|chi''|, c3 = 4|chi'|
          -> |<[L,chi]e, phi^_j>_rho| <= q0 sqrt(Lambda) + q1 V0 + q2 V1 + q3 V2
  G3      (int_{x>=10.25} Winf (b0')^2 c_e^2)^(1/2) -> ||zeta b0' e||_Winf <= G3 sqrt(Lambda) (ramp and x >= 16.25 together; T7's Hardy term is kept, so
          its boundary term is not needed: the whole b0'e term is counted a second time here)
  cc,c0pp sup_{x>=10.25} |c1'' + 2c0'|, |c0''|  (lower couplings of (I2)); c1 = b1 + b2', c0 = b1' + b0 = -8k'^2 - 10kk'' + kr,
          c1'' + 2c0' = -74k'k'' - 28kk''' + 3(kr)', c0'' = -26k''^2 - 36k'k''' - 10kk'''' + (kr)''  (sym43.py)
  S1ramp  ||W^(1/2) S1||_{L2(10.25,16.25)} <= (W(10.25) (2 |r||S2| + 4|S2|^2))^(1/2), norms on [9.25,17.25]  (cut-off of slope 1, IBP)
  Send    |S1(ell)| Winf(ell)^(1/2)
Winf = flattened weight; Winf <= Phi(1)^-4 (1+x^2)^-2, Phi(1) = 0.8828125 (Phi concave, x/X increasing).
usage: python3 -I lin43.py  -> out/lin43.json"""
import os, sys, json, math, hashlib, time
V43 = '/home/claude/s1spec/step4/p2/v43'; S4 = '/home/claude/s1spec/step4'
sys.dont_write_bytecode = True
sys.path[:0] = [V43, S4 + '/t7', S4 + '/t7/nlsym', S4 + '/p2/t8se', S4 + '/t6']
from flint import arb, arb_poly, ctx
ctx.prec = 80
import importlib.util
sp_ = importlib.util.spec_from_file_location('t6reader', S4 + '/t6/reader.py'); RD = importlib.util.module_from_spec(sp_); sp_.loader.exec_module(RD)
import nlterms43 as N4
sys.path.insert(0, S4 + '/t1'); from rep import STIP
ctx.prec = 80
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
def up(v): return math.nextafter(float(arb(v).upper()), math.inf)
def A(v): return arb(up(v))
def iv(a, b): return arb((a + b) / 2, (b - a) / 2 * (1 + 1e-15) + 1e-300) if a != b else arb(a)
JD = S4 + '/p2/t6c/jets'; RES = S4 + '/p2/t6c/residuals.json'; T7C = S4 + '/t7/constants.json'
C = json.load(open(T7C)); R6 = {r['slab']: r for r in json.load(open(RES))['per_slab']}
MU = arb(repr(C['meta']['closure']['mu_e'])); C1 = arb('0.5804'); EPS = arb('1e-5'); ST = arb(STIP)
XE = arb(32) - ST; X1 = arb(29) - ST; PHI1 = XE / (3 * (1 + XE * XE) ** (arb(1) / 3)); s_ = (1 / (2 * EPS.sqrt()) + C1).sqrt()
XS = arb('16.25')
rho = lambda x: (-(1 + x * x) ** (arb(2) / 3) / 4).exp()
W = lambda x: 1 / (1 + x * x) ** 2
H2 = lambda x: (x + 2 * x ** 3 / 3 + x ** 5 / 5) - (XS + 2 * XS ** 3 / 3 + XS ** 5 / 5)
KS2 = (PHI1 + 2 * s_) / rho(XS)
def ce2(x):                                        # c_e(x)^2 at the exact point x (increasing in x)
    return (PHI1 + 2 * s_) / rho(x) if float(x.upper()) <= 16.25 else KS2 + H2(x) / MU
FLAT = 1 / arb('0.8828125') ** 4
Sp = arb_poly([0, 0, 0, 0, 35, -84, 70, -20]); DP = [Sp]
for m in range(4): DP.append(DP[-1].derivative())
def chisup(a, b):
    """upper bounds of |chi^(m)|, m = 1..4, on [a, b]; chi = S((32 - (x + STIP))/3) clipped"""
    lo, hi = (XE - b) / 3, (XE - a) / 3; lo = max(float(lo.lower()), 0.0); hi = min(float(hi.upper()), 1.0)
    if hi <= lo: return [arb(0)] * 4
    out = []; n = 4
    for m in range(1, 5):
        v = max(up(abs(DP[m](iv(lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n) + arb(0, 1e-15)))) for i in range(n)); out.append(arb(v) / 3 ** m)
    return out
def mag(h): return max(abs(float(h[0])), abs(float(h[1])))
def main():
    t0 = time.time()
    PH, rint = N4.phi_sups(); ctx.prec = 80
    SPHI = arb(up(PH[0])); print('sup|phi^_j| <=', up(SPHI), f'({time.time()-t0:.0f}s)', flush=True)
    per = {}
    for s in range(2, 181):
        J = RD.jets(s, JD); X = J['x'].reshape(-1, 2); F = {k: J[k].reshape(-1, 2) for k in ('k0', 'k1', 'k2', 'k3', 'k4', 'b1', 'r', 'r1', 'r2')}
        g3 = arb(0); g3r = arb(0); cc = cp = 0.0; t = arb(0); q = [arb(0)] * 4; b2 = arb(0); cov = []
        for i in range(X.shape[0]):
            xa, xb = float(X[i, 0]), float(X[i, 1])
            if xb < 9.25: continue
            K = [arb(mag(F[f'k{m}'][i])) for m in range(5)]
            if xa <= 17.25: b2 += (arb(xb) - arb(xa)) * arb(mag(F['r'][i])) ** 2
            if xb >= 10.25:
                a = max(xa, 10.25); cov.append((a, xb)); dx = arb(xb) - arb(a); Wf = W(arb(a)) * (FLAT if xb > 100 else 1)
                b0p = 10 * K[1] * K[2] + 4 * K[0] * K[3]
                v = dx * Wf * b0p ** 2 * ce2(arb(xb)); g3 += v
                if a < 16.25: g3r += v
                r0, r1, r2 = (arb(mag(F[n_][i])) for n_ in ('r', 'r1', 'r2')); kr1 = K[1] * r0 + K[0] * r1
                cc = max(cc, up(3 * kr1 + 22 * K[1] * K[2] + 8 * K[0] * K[3] + 2 * (26 * K[1] * K[2] + 10 * K[0] * K[3])))
                cp = max(cp, up(K[2] * r0 + 2 * K[1] * r1 + K[0] * r2 + 26 * K[2] ** 2 + 36 * K[1] * K[3] + 10 * K[0] * K[4]))
            if xb > float(X1.lower()) and xa < float(XE.upper()):
                b1 = arb(mag(F['b1'][i])); u0 = max(xa, float(X1.lower())); u1 = min(xb, float(XE.upper()))
                n = max(1, math.ceil((u1 - u0) / 0.008)); pts = [u0 + (u1 - u0) * j / n for j in range(n)] + [u1]
                for p, r in zip(pts[:-1], pts[1:]):
                    c = chisup(arb(p), arb(r)); h = arb(r) - arb(p); rh = rho(arb(p)); E2 = ce2(arb(r)); iw = 1 / W(arb(r))
                    c0 = c[3] + K[0] ** 2 * c[1] + b1 * c[0]; c1 = 4 * c[2] + 2 * K[0] ** 2 * c[0]
                    t += h * rh * c0 ** 2 * E2; q[0] += h * rh * c0 * E2.sqrt()
                    for m, cm in ((1, c1), (2, 6 * c[1]), (3, 4 * c[0])): q[m] += h * rh ** 2 * cm ** 2 * iw
        ell = R6[s]['scalars']['range_ell']
        cov.sort(); e = 10.25                                       # the cells cover [10.25, ell]
        for a, b in cov:
            assert a <= e + 1e-12, (s, a, e); e = max(e, b)
        assert e >= ell[0] - 1e-9 and float(ell[0]) / 2 > 100, (s, e, ell)
        S2 = arb(repr(R6[s]['norms']['R2'])) / rho(arb('17.25')).sqrt()
        s1r = (W(arb('10.25')) * (2 * S2 * b2.sqrt() + 4 * S2 ** 2)).sqrt()
        se = arb(repr(R6[s]['scalars']['sup_S1_end'])) / (arb('0.8828125') * arb(repr(ell[0]))) ** 2
        per[s] = dict(G1=up(t.sqrt()), q=[up(SPHI * q[0])] + [up(SPHI * q[m].sqrt()) for m in (1, 2, 3)], G3=up(g3.sqrt()), G3ramp=up(g3r.sqrt()), cc=cc, c0pp=cp,
                      S1ramp=up(s1r), Send=up(se))
        if s in (2, 10, 60, 180): print(s, per[s], f'({time.time()-t0:.0f}s)', flush=True)
    args = dict(argv=sys.argv[1:], inputs={p: sha(p) for p in (T7C, RES, S4 + '/t7/run_v2se/nl_terms.json')}, 
                jets_sha256=hashlib.sha256(''.join(sha(f'{JD}/jets_{s:03d}.npz') for s in range(2, 181)).encode()).hexdigest(), code={p: sha(p) for p in (V43 + '/lin43.py', V43 + '/nlterms43.py')})
    json.dump(dict(args=args, sup_phi=up(SPHI), per_slab=per), open(V43 + '/out/lin43.json', 'w'), indent=1)
if __name__ == '__main__': main()
