"""[float/mp diagnostic, not a certificate] true sup over shapes of the verifier's far-sup formulas (closure.farsup, sramp_sup) at the trajectory
peak s = sqrt(Lambda_peak), with the Lean eiC literals, against the raw verifier doubles that n1_chart uses as boxes.  mpmath 40 digits,
golden-section + dense scan in the angle.  Purpose: how much room a Lean (or re-certified) producer of RampBox has."""
import mpmath as mp, json
mp.mp.dps = 40
raw = dict(sI1=mp.mpf('0.001160564936278624'), sI2=mp.mpf('0.015459208322197328'), far_w=mp.mpf('0.0005907035903341892'), S_ramp=mp.mpf('0.0007475057733935293'))
s = mp.sqrt(mp.mpf('2.8180157518940013e-15'))          # largest cell.hi of the Lean table (GS2Boot.lean doc)
s2 = mp.mpf('5.3085e-8')                               # LbarPeak literal
mu = mp.mpf(2) / 25; epsI = mp.mpf(3) / 100000; eps = mp.mpf(1) / 100000
KW = mp.mpf('2323000.0000000005'); PSI = mp.mpf('1.3050000000000002'); C1W = mp.mpf('0.8477000000000001'); c1 = mp.mpf('0.5804000000000001'); PHX = mp.mpf('1.0830000000000002')
K12 = mp.mpf('992.4000000000001'); KR16 = mp.exp((1 + mp.mpf('16.25') ** 2) ** (mp.mpf(2) / 3) / 4); PHI34 = mp.mpf('9854657.569177369')
def sup(f, n=20000):
    best = max((f(mp.pi / 2 * i / n), i) for i in range(n + 1))
    i = best[1]; a = mp.pi / 2 * max(i - 1, 0) / n; b = mp.pi / 2 * min(i + 1, n) / n
    for _ in range(200):
        m1 = a + (b - a) * mp.mpf('0.381966'); m2 = a + (b - a) * mp.mpf('0.618034')
        if f(m1) < f(m2): a = m1
        else: b = m2
    return max(f((a + b) / 2), best[0])
out = {}
for nm, ss in (('cell_hi', s), ('LbarPeak_5.3085e-8', s2)):
    def V(t): V0 = ss * mp.cos(t) / mp.sqrt(mu); V2 = ss * mp.sin(t) / mp.sqrt(mu * epsI); V1 = mp.sqrt(V0 * (V2 + C1W * V0)); return V0, V1, V2
    fI1 = lambda t: (lambda V0, V1, V2: mp.sqrt(V0 * KW * (PSI * V0 + 2 * V1)))(*V(t))
    fI2 = lambda t: (lambda V0, V1, V2: mp.sqrt(V1 * KW * (PSI * V1 + 2 * V2)))(*V(t))
    def AB(t): A = ss * mp.cos(t); B = ss * mp.sin(t) / mp.sqrt(eps); W1 = mp.sqrt(A * (B + c1 * A)); return A, B, W1
    s0 = lambda K: (lambda t: (lambda A, B, W1: mp.sqrt(A * K * (PHX * A + 2 * W1)))(*AB(t)))
    s1 = lambda K: (lambda t: (lambda A, B, W1: mp.sqrt(W1 * K * (PHX * W1 + 2 * B)))(*AB(t)))
    G1 = sup(fI1); G2 = sup(fI2); F0 = sup(s0(KR16)); H = mp.sqrt(PHI34) * ss / mp.sqrt(mu)
    farw = mp.sqrt(F0 ** 2 + H ** 2)
    Sr = max(sup(s0(K12)), sup(s1(K12)), sup(s0(KR16)), sup(s1(KR16)))
    out[nm] = {k: dict(true_sup=mp.nstr(v, 20), raw=mp.nstr(raw[k], 20), rel_room=mp.nstr(1 - v / raw[k], 6)) for k, v in (('sI1', G1), ('sI2', G2), ('far_w', farw), ('S_ramp', Sr))}
    # sliver: sI2' = (1+2.6995553401616733e-14) sI2 + 1.0797203077205731e-10 sI1  (f12_sliver F2)
    sl = (1 + mp.mpf('2.6995553401616733e-14')) * G2 + mp.mpf('1.0797203077205731e-10') * G1
    out[nm]['sI2_sliver'] = dict(true_sup=mp.nstr(sl, 20), raw=mp.nstr(raw['sI2'], 20), rel_room=mp.nstr(1 - sl / raw['sI2'], 6))
print(json.dumps(out, indent=1)); json.dump(out, open('../out/farsup_room.json', 'w'), indent=1)
