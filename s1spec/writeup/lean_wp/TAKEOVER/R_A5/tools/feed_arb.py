#!/usr/bin/env python3
"""R_A5 check, part 3 [arb 128 bit, outward; NOT pinned, feasibility of the RampBox producer]: sup over all shapes with Lambda <= peak^2,
peak = 5.3085e-8 (Lean SA.peak / LbarPeak literal), of the Lean derived-sup formulas (EIS/DerivedSups.lean supsV with the eiC literals of
EIS/Const.lean), against the RampBox literals (raw verifier doubles).  The formulas are nondecreasing in each norm, so on an angle box
[t0, t1] of the quarter circle the upper bound is the value at (cos t0, sin t1) (no interval dependency).  NBOX boxes.
  V-circle: mu (V0^2 + epsI V2^2) <= peak^2;  V1 <= sqrt(V0 (V2 + C1W V0));  sI1 = sqrt(V0 KW (PSI1W V0 + 2 V1)), sI2 = sqrt(V1 KW (PSI1W V1 + 2 V2)).
  (A,B)-circle: A^2 + eps B^2 <= peak^2; W1 <= sqrt(A (B + c1 A)); sset0(K) = sqrt(A K (PHX A + 2 W1)), sset1(K) = sqrt(W1 K (PHX W1 + 2 B)), K in {K12, KR16}.
  S0s = sset0(KR16) + sqrt(PHI34) V0   (independent maxima added: cruder than the verifier's joint circle, still far below the box).
  x-sliver [16.249, 16.25): |w''| <= (1 + 2.6995553401616733e-14) sI2 + 1.0797203077205731e-10 sI1  (f12_sliver F2, pinned v38/v39).
Output R_A5/out/feed_arb.json."""
import sys, os, json, math, time, hashlib
from flint import arb, ctx
ctx.prec = 128
T0 = time.time(); NBOX = int(os.environ.get('NBOX', '100000'))
A = lambda t: arb(t)
peak = A('5.3085e-8'); mu = A(2) / 25; epsI = A(3) / 100000; eps = A(1) / 100000
KW = A('2323000.0000000005'); PSI = A('1.3050000000000002'); C1W = A('0.8477000000000001'); c1 = A('0.5804000000000001'); PHX = A('1.0830000000000002')
K12 = A('992.4000000000001'); KR16 = ((1 + A('16.25') ** 2) ** (A(2) / 3) / 4).exp(); PHI34 = A('9854657.569177369')
RB = dict(w0=A('7.475057733935293e-4'), w1=A('0.001160564936278624'), w2=A('0.015459208322197328'))
up = lambda v: arb(v.upper())
hp = arb.pi() / 2
best = dict(sI1=arb(0), sI2=arb(0), s0_12=arb(0), s1_12=arb(0), s0_16=arb(0), s1_16=arb(0))
upd = lambda k, v: best.__setitem__(k, v if float(v.upper()) > float(best[k].upper()) else best[k])
for i in range(NBOX):
    t0 = hp * i / NBOX; t1 = hp * (i + 1) / NBOX
    c = up(t0.cos()); s_ = up(t1.sin())
    if i == NBOX - 1: s_ = arb(1)
    V0 = peak * c / mu.sqrt(); V2 = peak * s_ / (mu * epsI).sqrt(); V1 = (V0 * (V2 + C1W * V0)).sqrt()
    upd('sI1', up((V0 * KW * (PSI * V0 + 2 * V1)).sqrt())); upd('sI2', up((V1 * KW * (PSI * V1 + 2 * V2)).sqrt()))
    Aa = peak * c; Bb = peak * s_ / eps.sqrt(); W1 = (Aa * (Bb + c1 * Aa)).sqrt()
    for nm, K in (('12', K12), ('16', KR16)):
        upd('s0_' + nm, up((Aa * K * (PHX * Aa + 2 * W1)).sqrt())); upd('s1_' + nm, up((W1 * K * (PHX * W1 + 2 * Bb)).sqrt()))
Sramp = max(best['s0_12'], best['s1_12'], best['s0_16'], best['s1_16'], key=lambda v: float(v.upper()))
S0s = best['s0_16'] + PHI34.sqrt() * peak / mu.sqrt()
sliver = (1 + A('2.6995553401616733e-14')) * best['sI2'] + A('1.0797203077205731e-10') * best['sI1']
rows = dict(
    w1_far=dict(bound=best['sI1'], box=RB['w1'], what="|w'| <= sI1 on [16.25, 34.25]"),
    w2_far=dict(bound=best['sI2'], box=RB['w2'], what="|w''| <= sI2 on [16.25, 34.25]"),
    w2_sliver=dict(bound=sliver, box=RB['w2'], what="|w''| on x in [16.249, 16.25) via f12_sliver F2"),
    w0_w1_IR=dict(bound=Sramp, box=RB['w0'], what="max(|w|, |w'|) <= S_ramp on [10.25, 16.25] (covers the x-sliver for w, w')"),
    w0_far=dict(bound=S0s, box=RB['w0'], what="|w| <= S0s on [16.25, 34.25]"))
out = {}
allok = True
for k, r in rows.items():
    holds = bool((r['box'] - r['bound']).lower() > 0); allok = allok and holds
    out[k] = dict(what=r['what'], bound_upper=float(r['bound'].upper()), box=float(r['box'].mid()), holds=holds, rel_room=float((1 - r['bound'] / r['box']).lower()))
    print('%-10s bound %.12e box %.12e room %.3e %s   %s' % (k, out[k]['bound_upper'], out[k]['box'], out[k]['rel_room'], 'ok' if holds else 'FAILS', r['what']), flush=True)
res = dict(stage='R_A5 feed_arb (feasibility, not pinned)', peak='5.3085e-8', nbox=NBOX, rows=out, all_hold=allok,
           args=dict(argv=sys.argv[1:], env={'NBOX': os.environ.get('NBOX')}, python=sys.version.split()[0], script_sha256=hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()))
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'feed_arb.json'), 'w'), indent=1, sort_keys=True)
print('feed_arb all_hold', allok, '(%.0fs)' % (time.time() - T0))
