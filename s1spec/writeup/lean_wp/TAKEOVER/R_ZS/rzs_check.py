"""R_ZS independent checks (read-only review). Exact Fractions / big ints for the tight rows; arb cover for Q6.
Run: nice -n 19 python3 -I rzs_check.py   (RSS watchdog inside; no ulimit -v)."""
import sys, os, json, threading, time, hashlib
from fractions import Fraction as Fr
def _wd():
    while True:
        try:
            with open('/proc/self/status') as f:
                for l in f:
                    if l.startswith('VmRSS'):
                        if int(l.split()[1]) > 800*1024: os._exit(9)
        except Exception: pass
        time.sleep(0.5)
threading.Thread(target=_wd, daemon=True).start()
from flint import arb, ctx
ctx.prec = 192
out = {'args': {'argv': sys.argv, 'script_sha256': hashlib.sha256(open(__file__,'rb').read()).hexdigest()}, 'checks': []}
def chk(name, ok, **kw):
    out['checks'].append(dict(name=name, ok=bool(ok), **kw)); print(('PASS ' if ok else 'FAIL ') + name, kw)

# ---- T1: tight rows, exact -------------------------------------------------------------------
c = [Fr('0.0589'), Fr('0.032088'), Fr('0.031801'), Fr('0.013697')]
s = sum(x*x for x in c); chk('cone K3: sum of squares <= 0.07549^2 (exact)', s <= Fr('0.07549')**2, room_rel=float(1 - s/Fr('0.07549')**2))
f = [Fr('0.104966'), Fr('0.104305'), Fr('0.046019')]
s = sum(x*x for x in f) + 2*Fr('0.042457')**2
chk('far K3: sum of squares <= 0.1662^2 (exact)', s <= Fr('0.1662')**2, room_rel=float(1 - s/Fr('0.1662')**2))
# N2 final step: 1 + c*(810000/707281 + 707281/4100625) <= 1/wminExt for every c with c*3.3201 <= 1
cmax = 1/Fr('3.3201'); lhs = 1 + cmax*(Fr(810000,707281) + Fr(707281,4100625))
chk('N2: 1 + c(...) <= 1/0.715876 at c = 1/3.3201 (exact)', lhs <= 1/Fr('0.715876'), room_rel=float(1 - lhs*Fr('0.715876')))
chk('N2: x0 = (145/150)^4 identities', Fr(145,150)**4 == Fr(707281,810000) and Fr(16,81)*Fr(145,150)**4 == Fr(707281,4100625))
chk('pow cert 225', 225**123 * 10**(5000*7) <= 11425197**5000)
chk('pow cert 253', 253**123 * 10**(5000*6) <= 1145821**5000)
# N5 / consumed
chk('N5 exact', Fr('0.163')*Fr('1.53') <= Fr(1,4) and Fr('0.07074')*Fr('2.54') <= Fr('0.18') and Fr('0.07549')*Fr('2.38') <= Fr('0.18')
    and Fr('0.08756')*Fr('2.85') <= Fr(1,4) and Fr('0.1315')*Fr('2.28') <= Fr('0.3') and Fr('0.1662')*Fr('1.80') <= Fr('0.3'))
# horizon with F2 only (abar = 1e-6) and with the (1+1e-5) lam1 shift
chk('timeRatio cone at abar=1e-6 <= 1.6001e-7', Fr(1,50)**4/(1-4*Fr(1,10**6)) <= Fr('1.6001e-7'))
chk('timeRatio far  at abar=1e-6 <= 6.134e-9', Fr(1,113)**4/(1-4*Fr(1,10**6)) <= Fr('6.134e-9'))
chk("timeRatio coneFam' (shift) <= 1.6001e-7", Fr(100001,5000000)**4 <= Fr('1.6001e-7'))
chk("timeRatio farFam' (shift) <= 6.134e-9", Fr(100001,11300000)**4 <= Fr('6.134e-9'))

# ---- T2: Q6, certified cover of the axis-angle ranges (arb, y as a ball per cell) --------------
CU, A1, P = arb(816)/625, arb(3)/20000, arb(5123)/5000
ELL = (arb(3)/2).log()
H3 = (arb('2e-7'), arb('1e-5')); H2F = (arb('1e-6'), arb('5e-6')); YT = arb('379.6875')
def hull(a, b):
    lo, hi = arb(a), arb(b); return (lo + hi)/2 + arb(0, float(((hi - lo)/2).upper()) * (1 + 1e-12) + 1e-30)
def U(y): return CU*A1*(P*y.log()).exp()
def sob(E0, E1): return (E0/ELL + 2*(E0*E1).sqrt()).sqrt()
def V_H3(y):
    top = y.max(arb(75)); w = top/28; return sob(w*H3[0], w*H3[1])
def V_H2f(y): w = y/28; return sob(w*H2F[0], w*H2F[1])
def V_inc(y):
    L = (y/YT).log().upper()            # outward upper end of the enclosure of ln(y/YT); >= 0 on the cells used
    L = L if L > 0 else arb(0)
    return V_H3(YT) + L.sqrt() * (y/28*H2F[1]).sqrt()
def cover(name, a, b, lit, opts, n):
    a, b = Fr(a), Fr(b); worst = None; ok = True
    for i in range(n):
        lo = a + (b - a)*i/n; hi = a + (b - a)*(i + 1)/n
        y = hull(arb(lo.numerator)/lo.denominator, arb(hi.numerator)/hi.denominator)
        best = None
        for o in opts:
            try: v = (U(y) + o(lo, hi, y)).upper()
            except Exception: continue
            if v is None: continue
            best = v if best is None or v < best else best
        if best is None or not (best <= arb(lit)): ok = False
        worst = best if worst is None or (best is not None and best > worst) else worst
    chk(f'Q6 cover {name}: U + V <= {lit} on [{a},{b}] ({n} cells)', ok, worst=float(worst) if worst is not None else None)
o3 = lambda lo, hi, y: V_H3(y) if hi <= Fr('379.6875') else None
o2 = lambda lo, hi, y: V_H2f(y) if lo >= 90 else None
oi = lambda lo, hi, y: V_inc(y) if lo >= Fr('379.6875') else None
def wrap(f):
    def g(lo, hi, y):
        r = f(lo, hi, y)
        if r is None: raise ValueError
        return r
    return g
cover('AX300', 50, 300, '0.07357', [wrap(o3)], 4000)
# [300,380]: cells up to 379.6875 by (H3); the last sliver by the increment
cover('AXcone a', 300, '379.6875', '0.09308', [wrap(o3)], 4000)
cover('AXcone b', '379.6875', 380, '0.09308', [wrap(oi), wrap(o2)], 50)
cover('AX490', 380, 490, '0.1228', [wrap(o2), wrap(oi)], 4000)
cover('AX640', 490, 640, '0.1596', [wrap(o2), wrap(oi)], 4000)
cover('AX700', 640, 700, '0.1743', [wrap(o2), wrap(oi)], 2000)
# endpoint values (compare with the gate's arb column)
for y, lit, opts in ((300, '0.07357', [V_H3]), (380, '0.09308', [V_inc, V_H2f]), (490, '0.1228', [V_H2f, V_inc]), (640, '0.1596', [V_H2f, V_inc]), (700, '0.1743', [V_H2f, V_inc])):
    v = min((U(arb(y)) + o(arb(y))).upper() for o in opts)
    chk(f'endpoint A({y}) <= {lit}', v <= arb(lit), value=float(v))
# crude Z5/Z4 low-end bound: every base point of a cone cylinder has hand-off ray coordinate > 146
sin_a = arb('0.09308')/(1 + arb('0.09308')**2).sqrt()
ylow = 300 - 150 - (arb('0.00227') + arb(3)/4)*50*sin_a
chk('crude low end: y_c - 150 - (d0 + 3/4)*50*sin a > 146', ylow.lower() > 146, value=float(ylow.lower()))
yhi = 380 + 150 + (arb('0.00227') + arb(3)/4)*50*sin_a
chk('crude high end < 700 - 1e-5', yhi.upper() < 700 - arb('1e-5'), value=float(yhi.upper()))
out['all_ok'] = all(c['ok'] for c in out['checks'])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rzs_check.json'), 'w'), indent=1)
print('ALL OK' if out['all_ok'] else 'FAILURES', len(out['checks']))
