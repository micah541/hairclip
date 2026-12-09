#!/usr/bin/env python3
"""Float ESTIMATE (not certified): can the bootstrap `improve` constants for (F2) and the B1(c) strip row be
reached from Lambda <= peak with (i) box norms (each norm at its own max, as Glue/TipBoxNum does at the hand-off)
or (ii) the circle (joint) sup the verifier uses?   Lean formulas: ModM.modBoundsR2 (a,b)-row, EIS.sI2V.
usage: improve_peak.py <lean Hairclip dir>"""
import sys, re, math
root = sys.argv[1]
txt = open(root + '/EIS/Const.lean', encoding='utf-8').read()
def c(name):
    m = re.search(r'^\s*%s\s*:=\s*([-0-9.eE]+)' % re.escape(name), txt, re.M); return float(m.group(1))
mtxt = open(root + '/ModM/Const.lean', encoding='utf-8').read()
strip = float(re.search(r'stripABR2\s*:=\s*([-0-9.eE]+)', mtxt).group(1))
eps, mu, epsI = 1e-5, 0.08, 3e-5
CAB0, CABd, MAB, QAB, PHIAB = c('CAB0'), c('CAB0_dlead'), c('MAB'), c('QAB'), c('PHIAB')
FN0, FN1, C3, c1, C1W, KW, PSI1W = c('FN0'), c('FN1'), c('C3'), c('c1'), c('C1W'), c('KW'), c('PSI1W')
def Fn(al): return FN0*al + FN1*al**2 + C3*al**3
def ab(A, W1, B, al): return (CAB0 + CABd + MAB*al)*A + QAB*(A + W1 + B)**2 + PHIAB*Fn(al) + strip
def sI2(V0, V2):
    V1 = math.sqrt(V0*(V2 + C1W*V0)); return math.sqrt(V1*(KW*(PSI1W*V1 + 2*V2)))
for label, s in (('hand-off  sqrtL=5e-8', 5e-8), ('peak sqrtL=5.3085e-8', 5.3085e-8)):
    for al in (1.5e-4, 1.6e-4):
        A, B = s, s/math.sqrt(eps); W1 = math.sqrt(A*(B + c1*A))
        box = ab(A, W1, B, al)
        circ = 0
        for i in range(20001):
            t = (math.pi/2)*i/20000; A_, B_ = s*math.cos(t), s*math.sin(t)/math.sqrt(eps)
            circ = max(circ, ab(A_, math.sqrt(A_*(B_ + c1*A_)), B_, al))
        print(f'{label} alpha={al:g}: (a,b) bound  box {box:.5e}   circle {circ:.5e}   target c\' = 2.141e-7, member 1e-6')
    V0m, V2m = s/math.sqrt(mu), s/math.sqrt(mu*epsI)
    boxs = sI2(V0m, V2m)
    circs = max(sI2(V0m*math.cos((math.pi/2)*i/20000), V2m*math.sin((math.pi/2)*i/20000)) for i in range(20001))
    print(f'{label}: strip sup|w\'\'| (sI2V)  box {boxs:.5f}  circle {circs:.5f}   target 0.79*0.02 = 0.0158, member 0.02')
