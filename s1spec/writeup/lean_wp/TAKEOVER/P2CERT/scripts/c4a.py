"""[exact rationals] C4(1),(4),(5): the arithmetic `Arith0` of P2/Fixed0.lean for every slab with the certified numbers of C1 (c1_run1), C3 (c3_run1), C4(3) (c4_boot), and the closing numbers.
Lambda^2 = w(l)(mu + 1000 d_e)^2 <= (101/100)((2/l) N0^2 + 2 N0 N1) + 101 w(l) (1000 d_e)^2, 2 N0 N1 <= t N0^2 + N1^2/t;  l >= 444, w(l) <= 8e-8, d_e = 3.5e-14.
usage: c4a.py OUTFILE [--s1 q] (negative test: |S1|_w multiplied by q)"""
import sys, os, json; from fractions import Fraction as Q
O = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out'); q_ = lambda s: Q(str(s))
J = lambda f: [json.loads(l) for l in open(os.path.join(O, f))]
C1 = {d['slab']: d for d in J(sys.argv[sys.argv.index('--c1') + 1] if '--c1' in sys.argv else 'c1_run1.jsonl')}; C3 = {d['slab']: d for d in J('c3_run1.jsonl')}; B = json.load(open(os.path.join(O, 'c4_boot.json'))); W = json.load(open(os.path.join(O, 'c1w.json')))
neg = Q(sys.argv[sys.argv.index('--s1') + 1]) if '--s1' in sys.argv else Q(1)
K, Kp = Q(8), Q(sys.argv[sys.argv.index('--Kp') + 1]) if '--Kp' in sys.argv else Q(10); KK = K * Kp / (Kp - K); r0, th0, a, be, PHI = Q(3, 50), Q(1, 20), Q(2, 25), Q(1, 20), Q('4.12e-26')
def lin(C, Y):
    s, s5, t = Y; H0, H1, H2 = C['H0'] ** 2, C['H1'] ** 2, C['H2'] ** 2; L0, L1 = Q(101, 100) * (2 / C['l'] + t), Q(101, 100) / t; dl = 101 * Q('8e-8') * Q('3.5e-11') ** 2
    G0 = C['A1'] * s / 4 + C['A3'] / 2 + C['A4'] + C['kz'] * C['K3z'] / s5; G1 = C['A1'] + C['A3'] / 2; G2 = C['A1'] / (4 * s); F0 = Kp * C['xk'] * C['Cx'] * C['Nb'] / 2
    cn = C['km'] * C['m'] + C['m'] ** 2 / 3; F1 = cn * (1 + C['q'] / 2) + C['rm'] / 2
    P = KK * 2 * C['e1'] ** 2 + 2 * G0 + C['kz'] * (2 * C['K3'] + C['K3z'] * s5) + 3 * F0 + cn * C['q'] / 2 + C['rm'] / 2; R = 2 * G1 + 3 * F1
    L = KK * 2 * C['e2'] ** 2 + 2 * H0 * (G0 + F0) + 2 * H1 * (G1 + F1) + 2 * H2 * G2; t2 = C['s2'] + C['sm'] * C['kw'] + C['d1'] * C['s1']
    return P + L * L0, 2 * G2, R + L * L1, t2, L * dl, L
def check(C, Y, y0, y1, q1):
    P, Qb, R1, t2, Ld, L = lin(C, Y); R1 += y1; kap = Q(27, 100)
    return dict(P=(P + y0 + R1 * (kap + 1 / (2 * q1)), r0 - a / 2), Q=(Qb + R1 * q1 / 2, th0 - be / 2), Phi=(C['s1'] ** 2 / (4 * y1) + t2 ** 2 / (4 * y0) + Ld, PHI))
def fields(i):
    d = C1[i]; c = {k: q_(v) for k, v in {**d['norms'], **d['zone']}.items()}; r = C3[i]
    c.update(km=Q('5.61'), l=Q(444), Cx=q_(W['values']['Cx']), q=q_(W['values']['q']) + 2 * q_(d['zone']['d1']), Nb=Q(2, 10 ** 12), m=q_(B['sup_u1']), rm=q_(B['X']), sm=q_(B['S']), s1=q_(r['n1']) * neg, s2=q_(r['n2'])); return c
# S in the forcing term: the zone part of S meets k only in the zone: int w Z^2 |u k S| <= N0 (S_core |k|_w + S |k|_zone); effective sm*kw = forcing_over_N0 of C4(3)
def search(C):
    """float descent over the six free parameters, then rational values with 4 digits"""
    import math; Cf = {k: float(v) for k, v in C.items()}; R = lambda v: Q('%.4g' % math.exp(v)); vals = lambda p: [float(x / y) for x, y in check(C, tuple(map(R, p[:3])), *map(R, p[3:])).values()]; val = lambda p: math.log(sum(math.exp(60 * min(v, 10)) for v in vals(p))) / 60
    p = [math.log(v) for v in (.2, 1, 1, .006, .017, 2.2)]; b = val(p); st = .4
    while st > .004:
        imp = False
        for i in range(6):
            for sg in (1, -1):
                q = list(p); q[i] += sg * st; v = val(q)
                if v < b: b, p, imp = v, q, True
        for i in range(6):
            for k in range(i):
                for a, c in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                    q = list(p); q[i] += a * st; q[k] += c * st; v = val(q)
                    if v < b: b, p, imp = v, q, True
        if not imp: st /= 2
    return tuple(map(R, p[:3])), (max(vals(p)), *map(R, p[3:]))
if __name__ == '__main__':
    fo = q_(B['forcing_over_N0']); rows = []
    for i in sorted(C1):
        M = fields(i); M['l'] = q_(C1[i]['l'][0]); M['sm'], M['kw'] = fo, Q(1); Y, (v, y0, y1, q1) = search(M); c = check(M, Y, y0, y1, q1); L = lin(M, Y)
        rows.append(dict(slab=i, s=str(Y[0]), s5=str(Y[1]), t=str(Y[2]), y0=str(y0), y1=str(y1), q1=str(q1), lhs={k: '%.6g' % float(x) for k, (x, y) in c.items()}, room={k: '%.4f' % float(y / x) for k, (x, y) in c.items()}, ok=all(x <= y for x, y in c.values()), zone=['%.3g' % float(L[k]) for k in (0, 1, 2, 5)]))
    w = min(rows, key=lambda r: min(map(float, r['room'].values())))
    out = dict(cert='C4(1,4,5)', Kp=str(Kp), need=dict(P='1/50', Q='1/40', Phi='4.12e-26'), slabs=len(rows), all_slabs_ok=all(r['ok'] for r in rows), worst=w, rows=rows)
    # (5) closing
    Y0 = Q('1e-28') + PHI * 2 / a + Q('1e-41'); P4 = Q('4.4') * Q('2.7e-8') ** 2 + Q('1e-17'); Z4 = Q('1e-16') + Q(4 * 10 ** 10) * Y0 / be + (Q(4 * 10 ** 10) * Y0 + 2 * P4) / a + Q('1e-18')
    out['closing'] = dict(Y0='%.8g' % float(Y0), Y0_ok=Y0 <= Q('1.0302e-24') and Y0 <= Q('1.015e-12') ** 2, N0='%.6g' % float(Y0) ** .5, Phi4='%.6g' % float(P4), Phi4_ok=P4 <= Q('3.3e-15'), N4sq='%.6g' % float(Z4), N4='%.6g' % float(Z4) ** .5, N4_ok=Z4 <= Q('1.2e-6') ** 2, room_to_1p5e6='%.3f' % (1.5e-6 / float(Z4) ** .5))
    out['all'] = out['all_slabs_ok'] and out['closing']['Y0_ok'] and out['closing']['Phi4_ok'] and out['closing']['N4_ok']; json.dump(out, open(sys.argv[1], 'w'), indent=0); print(json.dumps({k: v for k, v in out.items() if k != 'rows'}))
