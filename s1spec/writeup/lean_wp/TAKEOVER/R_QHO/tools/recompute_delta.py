"""R_QHO independent recomputation of Delta_0..2 (Lemma U Step 8) from the Lean literals (NumUOuter.lean, OuterPad,
SA.abar, D253, phi253) with mpmath at 60 digits.  Written from the paper formula (lemmaU_v44.tex Step 8 + Lemma T(iv)),
fold rule written by hand from the class keys, not imported from the chain."""
import mpmath as mp, json, sys
mp.mp.dps = 60
F = lambda s: mp.mpf(s)
K = dict(Ko_00='1.339654723e4', Ko_01='1.800201803e3', Ko_10='3.333127179e0', Ko_11='1.049516329e4', Ko_12='1.800201664e3',
         Kzo_1_012='4.618836879e-1', Kzo_1_112='5.146675321e1', Kzo_1_113='2.842628232e0', Kzo_1_122='2.842628232e0',
         Ko_20='5.250285994e1', Ko_21='9.372184533e2', Ko_22='3.936542953e4', Ko_23='1.800201427e3',
         Kzo_2_022='7.017856658e0', Kzo_2_023='4.618836879e-1', Kzo_2_122='7.819853918e2', Kzo_2_123='7.971547646e1',
         Kzo_2_133='2.842628232e0', Kzo_2_222='1.439695606e2', Kzo_2_223='9.475427446e0', CXI='2.138861661e1')
K = {k: F(v) for k, v in K.items()}
FW = {0: F(0), 1: F('4.38743233423e3'), 2: F('4.83352165244e5')}; W33 = {0: F(0), 1: F(0), 2: F('8.00001493991e0')}
N = [F('8.289e-5'), F('1.016e-1'), F('1.35806e0'), F('2.535e4')]; bz = F('1.4306e-2'); z1 = F('5.08289e-1')
abar = F('2.140390000000001e-7'); bbar = abar
ell = mp.log(F(3)/2)
def run(ell_for_chip, phi):
    D253 = 1 + F(361147)/F(253)**4
    DP = D253*phi
    q = 1/(1-4*abar); chip = (F(15)/8)/ell_for_chip
    sob = mp.sqrt(N[2]/ell + 2*mp.sqrt(N[2])*mp.sqrt(N[3]))
    C222 = N[2]*sob; C223 = mp.sqrt(N[2])*sob*mp.sqrt(N[3])
    sup = {0: bz, 1: z1}
    Kf = {j: {k: K['Ko_%d%d' % (j, k)] for k in range(j+2)} for j in range(3)}; gen = {}
    for name, v in K.items():
        if not name.startswith('Kzo'): continue
        j = int(name[4]); idx = [int(c) for c in name[6:]]
        while len(idx) > 2 and any(x < 2 for x in idx):
            x = min([x for x in idx if x < 2], key=lambda x: sup[x]); idx.remove(x); v = v*sup[x]
        if len(idx) > 2: gen[(j, tuple(sorted(idx)))] = gen.get((j, tuple(sorted(idx))), 0) + v; continue
        a, b = sorted(idx)
        if a == b: Kf[j][a] = Kf[j].get(a, 0) + v
        else: Kf[j][a] = Kf[j].get(a, 0) + v/2; Kf[j][b] = Kf[j].get(b, 0) + v/2
    out = []
    for j in range(3):
        br = sum(Kf[j][k]*N[k] for k in Kf[j]) + gen.get((j, (2, 2, 2)), 0)*C222 + gen.get((j, (2, 2, 3)), 0)*C223 \
             + W33[j]*K['CXI']/3*C222 + FW[j]*N[2]
        DR = q*F(253)**-4*DP*br
        DRb = 8*bbar*chip/(253*(1-4*abar))*DP*N[j]
        out.append((DR*DP + DRb, DR, DRb, {k: float(v) for k, v in Kf[j].items()}, {str(k): float(v) for k, v in gen.items() if k[0] == j}))
    return out
exact = run(ell, mp.e**(F(1)/253000))
dag = run(F('4.054651e-1'), F(253000)/252999)
lit = [F('4.492953e-8'), F('6.791611e-6'), F('1.145914e-2')]
for j in range(3):
    print('Delta_%d exact-real %s  lit-inputs(chip via ell1_lo, phi hi) %s  literal %s  room %s' % (j, mp.nstr(exact[j][0], 15), mp.nstr(dag[j][0], 15), mp.nstr(lit[j], 7), mp.nstr(lit[j]/dag[j][0], 10)))
    print('   DeltaR %s  DeltaRb %s  Kf %s gen %s' % (mp.nstr(exact[j][1], 10), mp.nstr(exact[j][2], 6), exact[j][3], exact[j][4]))
