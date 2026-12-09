"""HJW_L: exact-rational pre-check of the Lean route for SAHypT.hjw (option U + tail anchor).

All Lean literals are read from the Lean sources (regex), as exact Fractions of their decimal text.
Checks (all exact):
  1. the Lean-structured L-coefficients l_k(alpha) (TotS.lean totS_L split with AM-GM kappa=(32,1,8)) agree with the
     stage's l_k (hjw_export.json, exact strings) -- report relative difference;
  2. Phi_Lean(a) = sum l_k^2/(4 delta n_k) at the Lean literals aU, a* vs the exported Phi literals;
  3. table cover facts: every A15 cell hi <= LU, N + twoC <= LU, au <= aU, kappa^2 N <= a*_hjw^2, N + twoC <= anchor hi;
  4. the Lean time-integration route: Xc = LU/2 + tau_march (max(r1U,0) LU + PhiU) + cT N/rho + twoC/2,
     cT = kappa^2 PhiT / a*^2, Xs = cT LF + F0;  need_m = X/(theta n_m) (m=1 via c1W and lam AM-GM).
"""
import re, json, sys, os
from fractions import Fraction as Fr

ROOT = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
EXP = '/home/claude/s1spec/step3nl_v4c_hjw/out/hjw_export.json'

def src(p): return open(os.path.join(ROOT, p), encoding='utf-8').read()
def field(txt, name):
    m = re.search(rf'^\s+{name} := ([-0-9.e]+)', txt, re.M); return Fr(m.group(1))
def defv(txt, name):
    m = re.search(rf'^def {name} : [ℝℚ] := ([-0-9.e/ ]+?)\s*$', txt, re.M)
    s = m.group(1).strip()
    if '/' in s: a, b = s.split('/'); return Fr(a.strip()) / Fr(b.strip())
    return Fr(s)

eis = src('EIS/Const.lean'); e02 = src('E02S/Const.lean')
E = {n: field(eis, n) for n in ('FN0 FN1 C3 FNW0 FNW1 FNW2 FNWd0 FNWd1 FNWd2 KAP NAB NP3 NH2 NP12 PHIAB BETAF '
                                'two_PSI1 PSI2 C1W c1 MU1 MU2').split()}
C = {n: field(e02, n) for n in 'f572 t22 t12 N3E2 NH2R NF12 GABN RA2 RB2 thOmega PI3 thFM'.split()}
dtx = src('Cells/Defs.lean')
eps, mu, eI = Fr(1, 100000), Fr(2, 25), Fr(3, 100000)
assert defv(dtx, 'epsQ') == eps and defv(dtx, 'muQ') == mu and defv(dtx, 'epsIQ') == eI
TH, DL = Fr(1, 20), Fr(1, 5)
k3, k1, k2 = Fr(32), Fr(1), Fr(8)

def lk(al):
    Fn = E['FN0'] * al + E['FN1'] * al**2 + E['C3'] * al**3
    FnW = E['FNW0'] * al + E['FNW1'] * al**2 + E['FNW2'] * al**3
    FnWd = E['FNWd0'] * al + E['FNWd1'] * al**2 + E['FNWd2'] * al**3
    FE2 = 1 + E['BETAF'] * (C['N3E2'] + 2 * al * C['NH2R']) + E['PHIAB'] * (C['NF12'] + al * (C['GABN'] + al * (C['RA2'] + C['RB2'])))
    np3 = E['NP3'] + 2 * al * E['NH2']
    ABc = E['PHIAB'] * Fn; BTc = E['BETAF'] * Fn
    gV0 = ABc * al * E['NAB'] + BTc * np3 + ABc * E['NP12']
    cA = C['f572'] * Fn
    cD = eps * FE2 * Fn; cW3 = cD * C['t22']; cB = cD * C['t12']
    cV1 = mu * FnW; cV0 = mu * (FnW * E['KAP'] + gV0)
    G2 = mu * eI * (FnWd + gV0)
    cV4, cV3, cV2 = G2, G2 * E['two_PSI1'], G2 * E['PSI2']
    return dict(A=cA, B=cB + cW3 * (k3 + E['c1'] / k3) / 2, D4=cD + cW3 / (2 * k3),
                V0=cV0 + cV1 * (k1 + E['C1W'] / k1) / 2,
                V2=cV2 + cV1 / (2 * k1) + cV3 * (k2 + E['C1W'] / k2) / 2, V4=cV4 + cV3 / (2 * k2))
nk = dict(A=C['thOmega'] - C['PI3'], B=1 - 1 / C['thFM'], D4=eps / 2, V0=(1 - TH) * mu * E['MU1'],
          V2=(1 - TH) * mu * (Fr(1, 2) + eI * E['MU2']), V4=(1 - TH) * mu * eI / 2)
assert all(v > 0 for v in nk.values())
def Phi(al):
    l = lk(al); return sum(l[k] ** 2 / (4 * DL * nk[k]) for k in nk)

X = json.load(open(EXP))
out = {}
# 1. l_k vs export
for key, a_lit in (('optionU', X['optionU']['lit']['alpha_up']), ('tail', X['tail']['lit']['a_star'])):
    a = Fr(a_lit); l = lk(a)
    exl = {k: Fr(v) for k, v in X[key]['l_k'].items()}
    alx = Fr(X[key]['Phi_exact_alpha' if key == 'optionU' else 'Phi_star_exact_alpha'])
    rel = {k: float(l[k] / exl[k] - 1) for k in l}
    out[f'lk_rel_{key}'] = rel; out[f'alpha_eval_{key}'] = dict(lean=float(a), stage=float(alx), lean_le_stage=a <= alx)
    print(key, 'lk rel diff (Lean l_k at Lean literal / stage l_k at stage alpha)', rel)
# 2. Phi
PU_lit = Fr(X['optionU']['lit']['Phi']); PT_lit = Fr(X['tail']['lit']['Phi_star'])
aU = Fr(X['optionU']['lit']['alpha_up']); aT = Fr(X['tail']['lit']['a_star'])
PU, PT = Phi(aU), Phi(aT)
out['PhiU'] = dict(lean=float(PU), lit=float(PU_lit), ok=PU <= PU_lit, ratio=float(PU / PU_lit))
out['PhiT'] = dict(lean=float(PT), lit=float(PT_lit), ok=PT <= PT_lit, ratio=float(PT / PT_lit))
print('Phi U', out['PhiU']); print('Phi T', out['PhiT'])
# 3. table
tt = src('Cells/Table.lean')
a15 = tt.split('def steps : List Step := [', 2)[1].split(']', 1)[0]
cellblk = tt.split('namespace A15', 1)[1].split('namespace A125', 1)[0]
his = [Fr(x) for x in re.findall(r'^def c\d+_hi : ℚ := ([0-9.e-]+)', cellblk, re.M)]
assert len(his) == 10, his
print('cell hi values found (A15 block):', len(his))
Dl = [Fr(x) for x in re.findall(r'D := ([0-9.e-]+)', a15)]; aul = [Fr(x) for x in re.findall(r'au := ([0-9.e-]+)', a15)]
L0l = [Fr(x) for x in re.findall(r'L0 := ([0-9.e-]+)', a15)]
tailblk = tt.split('def tail : Tail where', 1)[1].split('\n\n', 1)[0]
tg = lambda f: Fr(re.search(rf'^\s*{f} := ([0-9.e-]+)\s*$', tailblk, re.M).group(1))
N, rho, LF, kap = tg('N'), tg('rho'), tg('LF'), tg('kappa')
twoC = defv(tt, 'twoC')
LU = Fr(X['optionU']['lit']['Ly_hi']); r1U = Fr(X['optionU']['lit']['r1'])
anHi = Fr(X['tail']['lit']['anchor_Ly_hi']); r1T = Fr(X['tail']['lit']['r1_star'])
print('table: N', float(N), 'rho', float(rho), 'LF', float(LF), 'kappa', float(kap), 'twoC', float(twoC))
cov = dict(hi_le_LU=[h <= LU for h in his], max_hi=float(max(his)), N_twoC_le_LU=N + twoC <= LU,
           au_le_aU=all(a <= aU for a in aul), kN_le_aT2=kap**2 * N <= aT**2, N_twoC_le_anHi=N + twoC <= anHi, r1T_le0=r1T <= 0,
           kN_over_aT2=float(kap**2 * N / aT**2))
out['cover'] = cov; print('cover', cov)
# F0 Lean
fl0 = Fr(re.search(r'def flux0 : ℚ := ([0-9.e-]+)', tt).group(1)); fl2 = Fr(re.search(r'def flux2 : ℚ := ([0-9.e-]+)', tt).group(1))
F0 = (1 - Fr(1, 10**12)) * (mu * (fl0 + eI * fl2))
print('F0 Lean', float(F0), 'stage', X['tail']['F0'])
# 4. route
cons = src('SA/Consts.lean')
J = {m: defv(cons, f'J{m}') for m in (0, 1, 2, 4)}; S = {m: defv(cons, f's{m}') for m in (0, 1, 2, 4)}
kJ = defv(cons, 'kappaJ'); c1W = defv(cons, 'c1W')
lam = Fr(202448, 363003)
tau_march = sum(Dl, Fr(0))
def route(PUv, PTv, cT_mode):
    cT = kap**2 * PTv / aT**2 if cT_mode == 'kappa' else PTv / N
    Xc = LU / 2 + tau_march * (max(r1U, 0) * LU + PUv) + cT * N / rho + twoC / 2
    Xs = cT * LF + F0
    n = {0: mu * E['MU1'], 2: mu / 2 + mu * eI * E['MU2'], 4: mu * eI / 2}
    res = {}
    for m in (0, 1, 2, 4):
        if m != 1: nc, ns = Xc / (TH * n[m]), Xs / (TH * n[m])
        else:
            I0c, I0s, I2c, I2s = Xc / (TH * n[0]), Xs / (TH * n[0]), Xc / (TH * n[2]), Xs / (TH * n[2])
            nc = c1W * I0c + (lam * I0c + I2c / lam) / 2; ns = c1W * I0s + (lam * I0s + I2s / lam) / 2
        lc = J[m] * (1 + kJ)
        res[m] = dict(const_ok=nc <= lc, room_const=float(lc / nc), slope_ok=ns <= S[m], room_slope=float(S[m] / ns))
    return Xc, Xs, res
for nm, args in (('lit_kappa', (PU_lit, PT_lit, 'kappa')), ('lit_N', (PU_lit, PT_lit, 'N'))):
    Xc, Xs, res = route(*args)
    out[f'route_{nm}'] = dict(Xc=float(Xc), Xs=float(Xs), m={str(k): v for k, v in res.items()})
    print(nm, float(Xc), float(Xs), res)
json.dump(out, open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/HJW_L/out/lean_arith.json', 'w'), indent=1, default=str)
