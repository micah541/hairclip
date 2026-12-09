#!/usr/bin/env python3
"""N2PAD gate (Dec 9 2026): padded outer data N2supR2 for Lemma N (option (a) of TAKEOVER/LN/LN_REPORT.md).
Checks, at N2supR2 = (0.071470672, 0.33014011, 5.0625491):
  G1  N2supR <= N2supR2 (so every premise 'N2 <= N2supR' implies 'N2 <= N2supR2')         [exact]
  G2  Lean leaf chain (EhVec/C0of/C1of, SA/Consts literals) <= hairK/EhdispR literals       [exact, gen_leafR2.py]
  G3  N2supR2 <= 4 N2ref (SA leaf item 3; C0_2/C1_2 via the 4N2ref box, item 2 unchanged)   [exact]
  G4  Ehat(N2supR2) <= NumU Ehat literals (Ehat_numU of the bhat101 cert)                    [arb Lean form; gate form est]
  G5  Lemma N: nIIIneed2_k = N2supR2_k - inner_k  vs certified n_III_k (room = D5a budget)   [arb 256]
  G6  K6 (info): NumK6.oh_le is still at the pre-retune N2 (unchanged by N2PAD); oh0 at N2supR2 vs 9.797381e-10
  G7  consumer inventory (grep of the Lean tree; recorded in out/consumers.txt)
Literal-consuming downstream (Lemma U K2 slack, HJW, flux, bootstrap B2 rows, hairK) consumes the literals EhdispR,
hairK.C0/C1, not N2supR: G2 keeps those literals valid, so they are unchanged (checked structurally by G7)."""
import json, re, subprocess, sys
from fractions import Fraction as F
from flint import arb, fmpq, ctx
ctx.prec = 256
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
CERT = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
OUT = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/N2PAD/gate/out'
cert = json.load(open(CERT))['facts']
def A(s): f = F(s); return arb(fmpq(f.numerator, f.denominator))
N2R2s = ['0.071470672', '0.33014011', '5.0625491']
L = {}
for f in ('/SA/Consts.lean', '/SA/ConstsR.lean'):
    for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.eE+-]+)\s*$', open(LEAN + f, encoding='utf-8').read(), re.M): L[m.group(1)] = m.group(2)
N2Rs = [L['N2_0R'], L['N2_1R'], L['N2_2R']]
rows = []
def row(id_, what, ok, **kw):
    rows.append(dict(id=id_, what=what, status='PASS' if ok else 'FAIL', **kw))
# G1, G3
for k in range(3):
    row('G1.%d' % k, 'N2supR_%d <= N2supR2_%d' % (k, k), F(N2Rs[k]) <= F(N2R2s[k]), N2supR=N2Rs[k], N2supR2=N2R2s[k],
        pad_rel=float(F(N2R2s[k]) / F(N2Rs[k]) - 1))
    lo = arb(cert['N2sup'][str(k)]['arb'])
    row('G1c.%d' % k, 'cert Lemma N enclosure upper <= N2supR2_%d' % k, A(N2R2s[k]) > lo.upper() if False else bool(arb(lo.upper()) <= A(N2R2s[k])))
    row('G3.%d' % k, 'N2supR2_%d <= 4 N2ref_%d' % (k, k), F(N2R2s[k]) <= 4 * F(('1/10', '2/10', '5')[k]),
        ratio=float(4 * F(('1/10', '2/10', '5')[k]) / F(N2R2s[k])))
# G2: exact chain (gen_leafR2.py writes leaf_litsR2.json + LeafBoxR2.lean)
r = subprocess.run([sys.executable, '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/N2PAD/tools/gen_leafR2.py',
                    OUT + '/leaf_litsR2.json', OUT + '/LeafBoxR2.lean'], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
lj = json.load(open(OUT + '/leaf_litsR2.json'))
for kk, (ok, room) in lj['checks'].items():
    row('G2.' + kk, 'exact Lean leaf chain at N2supR2: %s (literal/value)' % kk, ok, room=room)
# arb Lean-form Ehat, C0, C1
HO = [A('1e-8') + A('1e-6'), A('1e-6') + A('5e-6'), A('1e-3') + A('1e-5')]
GP = [A(L['gp%d' % j]) for j in range(3)]; F2_ = [A(L['F2_%d' % j]) for j in range(3)]
DSRC = [A(L['Dsrc%d' % j]) for j in range(3)]; DS = [A(L['Ds%d' % j]) for j in range(3)]
GH = [[0, 0, 0], [A(L['G10']), 0, 0], [A(L['G20']), A(L['G21']), 0]]
KAP = [[A(L['kap%d%d' % (i, j)]) for j in range(3)] for i in range(3)]
E28 = 1 / arb(28) ** 4
def rsup(gp, f2, a): return a + 2 * (f2 / gp ** 2) + 2 * (f2.sqrt() / gp) * (a + f2 / gp ** 2).sqrt()
def Eh(N2):
    E = []
    for j in range(3):
        a = HO[j] + DSRC[j] + (sum((GH[j][k] * E28 * E[k] for k in range(j)), arb(0)) + sum((KAP[j][k] * N2[k] for k in range(3)), arb(0))) / GP[j]
        E.append(rsup(GP[j], F2_[j], a))
    return E
N2a = [A(x) for x in N2R2s]; N2o = [A(x) for x in N2Rs]
E2 = Eh(N2a); E1 = Eh(N2o)
for j in range(3):
    lit = A(cert['Ehat_numU'][str(j)]['literal'])
    row('G4.%d' % j, 'Lean-form Ehat_%d(N2supR2) <= NumU literal %s' % (j, cert['Ehat_numU'][str(j)]['literal']),
        bool(E2[j] < lit), value=E2[j].str(15), room=(lit / E2[j]).str(10))
    # gate (R-sup) form: cert enclosure (max of both forms at N2supR) + Lean-form increment   [est]
    up = arb(arb(cert['Ehat'][str(j)]['arb']).upper()) + (E2[j] - E1[j])
    row('G4e.%d' % j, '[est] cert Ehat_%d upper + Lean-form increment <= NumU literal and <= EhdispR' % j,
        bool(up < lit and up < A(('1.2004e-6', '1.0442e-4', '0.0567904')[j])), value=up.str(15), increment=(E2[j] - E1[j]).str(5))
# G5 Lemma N
p = A('5123/5000'); cU = A('816/625'); bb = A('2.354880000000001e-9'); DL = A('3.2224577463e-6')
a1 = A('3/20000'); ab = A('2.140390000000001e-7')
cdU = cU * (bb + DL * a1 + p * ab * a1) / (p * (A('1/4') - ab))
l1 = (arb(3) / 2).log(); c = (-arb(6) / 5).exp(); wex = 1 / (c + 1 + c * 16 / 81)
Bh = [A('4.92217e-6'), A('5.64998e-4'), A('0.370787')]
P700 = (arb(700).log() * p).exp()
def inner(k): return 2 * ((2 * Bh[k] / wex).sqrt() + p ** k * cdU * P700 * l1.sqrt()) ** 2
NIII = {}
for k in range(3):
    ie = inner(k); niii = arb(cert['N2sup'][str(k)]['arb']) - ie
    need2 = N2a[k] - ie; need1 = N2o[k] - ie
    NIII[k] = dict(nIIIneed2=need2.str(22), nIII_cert=niii.str(22), room_abs=(need2 - niii).str(6),
                   room_rel_of_need=((need2 - niii) / need2).str(6), old_room_abs=(need1 - niii).str(5))
    row('G5.%d' % k, 'Lemma N: cert n_III_%d < nIIIneed2_%d = N2supR2_%d - inner_%d (D5a budget)' % (k, k, k, k),
        bool(need2 - niii > 0), **NIII[k])
    row('G5n.%d' % k, 'nIIIneed2_%d >= 0' % k, bool(need2 > 0))
# G6 K6 info
k6 = A('5.84251055786477e-9') * N2a[0] + A('1.70282351482779e-9') * N2a[1] + A('1e-20')
rows.append(dict(id='G6', what='[info] K6 oh0 at N2supR2 <= 9.797381e-10 (retune re-chosen intermediate; K6 Lean itself is still at the pre-retune N2, unchanged by N2PAD)',
                 status='INFO', value=k6.str(12), ok_at_9797381=bool(k6 <= A('9.797381e-10')), room=(A('9.797381e-10') / k6).str(10)))
ac = 1 / (1 + A('0.11') ** 2) ** 2
k1t = A('1.5226e-9') * A('1249/1000') * ac; k1s = A('2.9583e-12') + A('1e-20') + k6 + A('8.738272649190335e-10')
cons = subprocess.run(['grep', '-rlE', r'lemmaD_level0|lemmaD0_constants', '--include=*.lean', '.'], cwd=LEAN, capture_output=True, text=True).stdout.split()
cons = [f for f in cons if not f.startswith('./K6/')]
rows.append(dict(id='G6b', what='[info] K6 level-0 C1_0 closure at N2supR2 without the 9.797e-10 intermediate (sum <= 1.5226e-9 r0 ac); consumers of lemmaD_level0 outside K6/',
                 status='INFO', ok=bool(k1s < k1t), room=(k1t / k1s).str(10), consumers_outside_K6=cons))
# G7 consumers
g = subprocess.run(['grep', '-rnE', r'N2supR\b|N2_[012]R\b|hairK_leaf|hairK_F1|SA_leaf_holdsR\b|SA_leaf_statementR\b|eh_box_supR\b|C[01]_[01]_supR\b',
                    '--include=*.lean', '.'], cwd=LEAN, capture_output=True, text=True).stdout
open(OUT + '/consumers.txt', 'w').write(g)
files = sorted(set(l.split(':')[0] for l in g.splitlines()))
rows.append(dict(id='G7', what='Lean files referencing N2supR / leafR declarations', status='INFO', files=files))
fails = [r_['id'] for r_ in rows if r_['status'] == 'FAIL']
json.dump(dict(N2supR2=N2R2s, rows=rows, fails=fails), open(OUT + '/n2pad_gate.json', 'w'), indent=1)
for r_ in rows: print(r_['id'], r_['status'], {k: v for k, v in r_.items() if k not in ('id', 'status', 'what', 'files')})
print('files:', files)
print('N2PAD GATE:', 'ALL PASS' if not fails else 'FAIL ' + str(fails))
sys.exit(1 if fails else 0)
