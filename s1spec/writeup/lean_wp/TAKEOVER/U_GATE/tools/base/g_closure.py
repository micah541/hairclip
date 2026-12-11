"""LU_GATE: Lean-shaped (K1)/(K2)/(K3)/U-fine closure of Lemma U (Prop. U, LU:247-278; Lemma N LU:362; (A)-side rule (R-sup)).

Written from the paper formulas (lemmaU_v44.tex Prop. U, Steps 6-7, Lemma launch, Lemma N, Lemma W) with the conventions documented in
assemble_U.py (C_j = Gamma_1 + |2j-1| + delta_j2, Delta_j = DeltaR_j D(253) phi(253) + DeltaR^b_j, sweeps at the cell's left end, Ubar at
1.5 x the right end).  Every input is passed as an arb (a literal as an exact ball, or a certified enclosure).  No fixed-point iteration:
Bhat is an INPUT; the closure checks B_j(centre; Bhat) <= Bhat_j for the late centre and every present cell."""
from flint import arb
from common import A, Q, upf, lof

def lemmaN(I, Bh, beta=2):
    p = I['p']
    return [2 * ((beta * Bh[k] / I['wmin']).sqrt() + p ** k * I['cdU'] * (arb(700).log() * p).exp() * I['ell'].sqrt()) ** 2 + I['nIII'][k] for k in range(3)]

def A_side(I, Bh, beta=2):
    """(K1) rule (R-sup) of the repaired (A): A_j = A0R_j + (sum_k kappa_o_jk N2_k + cpl_j)/gp_j, E_j = A_j + 2Fg^2 + 2 Fg sqrt(A_j + Fg^2),
    cpl_j = sum_{k<j} Ghat_core_jk eps28 (E_k - EA0_k);  C0_k = (Ehat_k + Dsrc_k)/(r_k a_c);  C1_k = C1_0_k + sum_i kappa_o_ki N2_i/(r_k a_c)"""
    n2 = lemmaN(I, Bh, beta); eps28 = arb(28) ** -4; E = []
    for j in range(3):
        cpl = sum((I['GHC'][j][k] * eps28 * (E[k] - I['EA0'][k]) for k in range(j)), arb(0))
        Aj = I['A0R'][j] + (sum((I['KO'][j][k] * n2[k] for k in range(3)), arb(0)) + cpl) / I['GP'][j]
        E.append(Aj + 2 * I['FG'][j] ** 2 + 2 * I['FG'][j] * (Aj + I['FG'][j] ** 2).sqrt())
    EH = I['EH']
    C0 = [(EH[k] + I['DSRC'][k]) / (I['RX'][k] * I['AC']) for k in range(2)]
    C1 = [I['C10'][k] + sum((I['KO'][k][i] * n2[i] for i in range(3)), arb(0)) / (I['RX'][k] * I['AC']) for k in range(2)]
    return dict(N2=n2, A2=E, C0=C0, C1=C1)

def centre(I, sw, launch, Phi, C0, C1, parts=False):
    p = I['p']; EH = I['EH']; LN2 = arb(2).log(); eps28 = arb(28) ** -4
    dU = [(p ** j * I['cdU'] * (arb(56).log() * p).exp()) ** 2 * LN2 for j in range(3)]
    J = eps28 * sw['Sigma_E']
    Ek = [(EH[j].sqrt() + dU[j].sqrt()) ** 2 for j in range(3)]
    Dk = [sw['S_X'] * C0[k] + C1[k] * sw['Sigma_X'] for k in range(2)]
    X = {1: J * Ek[1]}
    x2a = J * Ek[2]; x2b = (Dk[0].sqrt() + (J * p ** 4 * dU[0]).sqrt()) ** 2
    X[2] = x2a if x2a.upper() <= x2b.upper() else x2b
    X[3] = (Dk[1].sqrt() + (J * p ** 6 * dU[0]).sqrt()) ** 2
    JF = J * Ek[2]; JG = 2 * (X[3] + I['Lmax'] ** 2 * JF / 4); P2 = 2 * I['R'] * I['D28p'] * Ek[2]
    S33 = I['c33'] * P2.sqrt() * (JF / LN2.sqrt() + arb(2).sqrt() * JF ** (arb(3) / 4) * JG ** (arb(1) / 4))
    T223 = I['c223'] * (P2 * (JF / LN2 + 2 * (JF * JG).sqrt())).sqrt() * X[3].sqrt()
    cminus = arb(1) / 4 - I['abar']; cplus_b = arb(1) / 4 + I['abar'] + I['bbar'] / 28
    surp = [(1 - 4 * I['abar']) * I['g'] - I['GH'][k][k] * I['D28p'] for k in range(3)]
    assert surp[0] > 0 and surp[1] > 0
    C1b = I['Gam1'] + 1; C2b = I['Gam1'] + 4
    bden = cminus * I['KB'] - I['bbar'] * (C1b + I['KB'] / 28)
    assert cminus * I['KB'] - 2 * I['bbar'] * (C2b + I['KB'] / 28) > 0 and bden > 0
    B = []; P = []
    for j in range(3):
        d = dict(launch=launch[j], inflow=cplus_b * sw['Sigma_in'] * Ek[j],
                 rampE=sum((I['K'][j][k] * J * Ek[k] for k in I['K'][j] if k <= j), arb(0)),
                 rampX=sum((I['K'][j][k] * X[k] for k in I['K'][j] if k > j), arb(0)),
                 rs=(sw['Sigma_rs2'] * Ek[2] if j == 2 else arb(0)),
                 foot=(I['footw'][j] * JF if j >= 1 else arb(0)), S33=(S33 if j == 2 else arb(0)), T223=(T223 if j == 2 else arb(0)),
                 coupling=sum((I['GH'][j][k] * (J * Ek[k] + I['D28p'] * B[k] / surp[k]) for k in range(j)), arb(0)),
                 b=(I['bbar'] * B[1] / bden if j == 2 else arb(0)), outer=I['outer'][j])
        tot = sum(d.values(), arb(0)); Bj = (tot.sqrt() + Phi[j]) ** 2
        B.append(arb(upf(Bj))); d['Phi'] = Phi[j]; P.append(d)
    return (B, P, dict(X=X, D=Dk, Ek=Ek, JF=JF, JG=JG, b_absorber_factor=cminus * I['KB'] / (2 * I['bbar'] * (C2b + I['KB'] / 28)))) if parts else B

def S01(I, B):
    S0 = (B[0] / (I['wmin'] * I['ell']) + 2 * (B[0] * B[1]).sqrt() / I['wmin']).sqrt()
    S1 = (B[1] / (I['wmin'] * I['ell']) + 2 * (B[1] * B[2]).sqrt() / I['wmin']).sqrt()
    return S0, S1

def closure(I, Bh):
    """returns per-centre B, slacks Bh/B, U-fine max, (K1) A(2), C0/C1, (K3) margins"""
    Aside = A_side(I, Bh)
    EH = I['EH']; H2, H3 = I['H2'], I['H3']; out = {}
    late_launch = [((I['CAD'] * EH[j]).sqrt() + I['Din'][j].sqrt()) ** 2 + I['qD'] * 2 * Bh[j] for j in range(3)]
    out['late'] = centre(I, I['sw']['56'], late_launch, I['Phi']['late'], I['C0'], I['C1'], parts=True)
    for c in I['cells']:
        launch = [c['c2'] * H2[j] + c['c3'] * H3[j] for j in range(3)]
        out[c['name']] = centre(I, I['sw'][c['sw']], launch, I['Phi'][c['sw']], I['C0'], I['C1'], parts=True)
    slack = {}; worst = None
    for n, v in out.items():
        for j in range(3):
            r = Bh[j] / v[0][j]
            slack[(n, j)] = r
            if worst is None or r.lower() < worst[0].lower(): worst = (r, n, j)
    uf = [max((out[c['name']][0][j] for c in I['cells'] if c['ufine']), key=lambda x: x.upper()) for j in range(3)]
    # (K3) window Sobolev margins: late (Ubar = U1(84)) and present cells inside zones I/II (right end <= 168.67)
    U1 = lambda y: I['c13'] * I['alpha1'] * (arb(y).log() * I['p']).exp()
    k3 = {}
    Bl = out['late'][0]; S0, S1 = S01(I, Bl); Ul = U1(84)
    k3['late'] = dict(M0=I['M0'] / (Ul + S0), M1=I['M1'] / (I['p'] * Ul + S1), M0z=I['M0z'] / S0)
    for c in I['cells']:
        if not c['zoneI_II']: continue
        Bc = out[c['name']][0]; S0, S1 = S01(I, Bc); Ub = U1(c['Ubar_at'])
        k3[c['name']] = dict(M0=I['M0'] / (Ub + S0), M1=I['M1'] / (I['p'] * Ub + S1), M0z=I['M0z'] / S0)
    S0h, S1h = S01(I, [2 * x for x in Bh])
    return dict(out=out, slack=slack, worst=worst, ufine=uf, Aside=Aside, K3=k3, S1_2Bhat=S1h)
