#!/usr/bin/env python3
"""LN gate: Lemma N (LU:392-399) at N2supR in Lean shape.
outer_k <= inner_k + Z3_k,  inner_k = 2 (sqrt(beta Bh_k / w) + p^k cdU 700^p sqrt(l1))^2, beta = 2 (MemB3Ua),
Z3_k = zone-III part (r >= 253 lam1) = premise (D5a).  Question: with which w / cdU is inner_k + NIII_cert <= N2supR_k?
NIII_cert reconstructed as N2sup_cert_arb - inner_exact (retune used lemmaN(I0, Bh_new) with I0 exact wmin, cdU, l1)."""
import json, sys
from flint import arb, fmpq, ctx
ctx.prec = 256
Q = lambda s: arb(fmpq(*s)) if isinstance(s, tuple) else arb(s)
def dec(s):
    from fractions import Fraction as F; f = F(s); return arb(fmpq(f.numerator, f.denominator))
CERT = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
d = json.load(open(CERT))['facts']
p = dec('5123/5000'); cU = dec('816/625'); bb = dec('2.354880000000001e-9'); DL = dec('3.2224577463e-6')
a1 = dec('3/20000'); ab = dec('2.140390000000001e-7')
cdU = cU * (bb + DL * a1 + p * ab * a1) / (p * (dec('1/4') - ab))   # Lean LemmaU.cdU (exact rational)
l1 = (arb(3) / 2).log()
c = (-arb(6) / 5).exp()
wex = 1 / (c + 1 + c * 16 / 81)                       # W(0) = W(l1) = min of W on [0, l1]
wL = dec('73492/100000')
Bh = [dec('4.92217e-6'), dec('5.64998e-4'), dec('0.370787')]
N2lit = [dec('0.071470642948610723'), dec('0.3301399719288424'), dec('5.0625469789651517')]
N2arb = [arb(d['N2sup'][str(k)]['arb']) for k in range(3)]
P700 = (arb(700).log() * p).exp()
def inner(k, w, cd):
    return 2 * ((2 * Bh[k] / w).sqrt() + p ** k * cd * P700 * l1.sqrt()) ** 2
rows = []; ok = True
for k in range(3):
    ie = inner(k, wex, cdU)
    niii = N2arb[k] - ie                                  # certified n_III_k (max(own, chain)) used by the retune
    for tag, w, cd in (('exact w, exact cdU', wex, cdU), ('Lean wminU=0.73492, exact cdU', wL, cdU),
                       ('Lean wminU, cdU<=1.46343e-8', wL, dec('1.46343e-8'))):
        room = N2lit[k] - inner(k, w, cd) - niii
        rows.append(dict(k=k, route=tag, inner=inner(k, w, cd).str(22), nIII=niii.str(22),
                         room_abs=room.str(5), room_rel=(room / N2lit[k]).str(5), passes=bool(room > 0)))
    # what a D5a producer must deliver at N2supR with exact w: nIII_need = N2lit - inner_exact
    rows.append(dict(k=k, route='nIII budget at N2supR (exact inner)', nIII_need=(N2lit[k] - ie).str(22),
                     slack_vs_cert_nIII=(N2lit[k] - ie - niii).str(5)))
    # inner as fraction of N2
    rows.append(dict(k=k, route='share', inner_over_N2=(ie / N2lit[k]).str(6), nIII_over_N2=(niii / N2lit[k]).str(6),
                     delta_term=(p ** k * cdU * P700 * l1.sqrt()).str(8)))
print(json.dumps(dict(wex=wex.str(25), cdU=cdU.str(25), rows=rows), indent=1))

# ---- Lean-route rows (the route of Glue/LemmaN*.lean): w = wExU = W(0) exact (closed form), exact cdU,
# nIIIneed_k := N2supR_k - inner_k  (the explicit zone-III premise of the Lean theorem; D5a's target number).
summary = []
for k in range(3):
    ie = inner(k, wex, cdU); niii = N2arb[k] - ie; need = N2lit[k] - ie
    summary.append(dict(row='LN.need.%d' % k, what='cert n_III_%d <= nIIIneed_%d = N2supR_%d - inner_%d (D5a target)' % (k, k, k, k),
                        nIIIneed=need.str(22), nIII_cert=niii.str(22), room_abs=(need - niii).str(5), status='PASS' if need - niii > 0 else 'FAIL'))
# crude Lean-provable facts: wExU >= 0.73492 (WU_zero_ge), cdU <= 1.46343e-8, 700^p <= 700 (1 + 0.0246*699) ~ crude, sqrt(l1) <= 1
crude_w = dec('73492/100000'); crude_P = dec('700') * (1 + dec('123/5000') * 699)
for k in range(3):
    ic = 2 * ((2 * Bh[k] / crude_w).sqrt() + p ** k * dec('1.46343e-8') * crude_P * 1) ** 2
    summary.append(dict(row='LN.crude.%d' % k, what='crude inner_%d (w>=0.73492, 700^p <= 700(1+0.0246*699), sqrt l1<=1) <= N2supR_%d (nIIIneed >= 0)' % (k, k),
                        crude=ic.str(12), N2supR=N2lit[k].str(20), ratio=(ic / N2lit[k]).str(6), status='PASS' if ic < N2lit[k] else 'FAIL'))
# geometry of the window cover
Y = arb(700)
summary.append(dict(row='LN.geo.1', what='Y/1.5 <= 350 + l1-window end: 700/1.5 <= 525', status='PASS' if Y / dec('1.5') <= 525 else 'FAIL'))
summary.append(dict(row='LN.geo.2', what='window centres >= 56 lam: 350/1.5 >= 56', status='PASS' if dec('350') / dec('1.5') >= 56 else 'FAIL'))
summary.append(dict(row='LN.wminU', what='Lean wminU = 0.73492 route: FAILS at N2supR (rows above, k=0,1,2); the Lean proof uses wExU', status='INFO'))
print(json.dumps(dict(summary=summary), indent=1))
assert all(r['status'] in ('PASS', 'INFO') for r in summary)
print('LN GATE: ALL PASS (Lean route: exact w, nIIIneed premise)')
