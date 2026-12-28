"""[exact rationals] the rows of P2W2/RowData.lean and an exact replica of the check `Row.OK` (P2W2/Row.lean).
Input: P2CERT/out/{c1_run1,c3_run1}.jsonl (certified norms), WITN2/out/c4n2_run1.json (exact numbers g.., rm, f, mub, Young parameters).
Every number is rounded outward (up; l0 down) to a fixed decimal scale per field.   usage: rows.py OUT.json [--lean DIR]"""
import sys, os, json, math; from fractions import Fraction as Q
H = os.path.dirname(os.path.abspath(__file__)); P = os.path.join(H, '../../P2CERT/out'); q_ = lambda s: Q(str(s))
J = lambda f: {d['slab']: d for d in map(json.loads, open(os.path.join(P, f)))}
C1, C3 = J('c1_run1.jsonl'), J('c3_run1.jsonl'); N = json.load(open(os.path.join(H, '../out/c4n2_run1.json'))); assert N['all'] and N['l1_ok']; R = {r['slab']: r for r in N['rows']}
qA0, qA1, qA2, qA3, qA4 = Q(11, 10**13), Q(4123281, 10**17), Q(739593, 5 * 10**14), Q(310477, 625 * 10**10), Q(14, 10**7); qW, qde = Q(5, 10**5), Q(35, 10**15)
CU1, CU2, CU3 = Q(195, 100) * qA1**2 + 2 * qA1 * qA2, Q(263, 100) * qA2**2 + 2 * qA2 * qA3, Q(292, 100) * qA3**2 + 2 * qA3 * qA4
qdl = 101 * Q(8, 10**8) * (1000 * qde)**2; Elo, Ehi = Q(8579398, 10**8), Q(8579399, 10**8)
# field, decimal scale, direction
F = [('l0', 6, -1), ('l1', 6, 1), ('A1', 16, 1), ('A3', 21, 1), ('A4', 26, 1), ('Ak', 26, 1), ('d1', 12, 1), ('kz', 16, 1), ('K3', 7, 1), ('K3z', 14, 1), ('e1', 12, 1), ('e2', 10, 1), ('H0', 5, 1), ('H1', 8, 1), ('H2', 12, 1), ('gk', 6, 1), ('kw', 6, 1),
     ('s1', 21, 1), ('s2', 21, 1), ('m', 13, 1), ('rm', 13, 1), ('f', 24, 1), ('s', 8, 0), ('s5', 8, 0), ('t', 8, 0), ('y0', 9, 0), ('y1', 9, 0), ('q1', 6, 0), ('mu', 20, 1), ('Lb', 24, 1), ('uk', 16, 1), ('j1', 6, 1), ('j2', 9, 1),
     ('g1', 6, 1), ('g2', 6, 1), ('g3', 6, 1), ('g4', 6, 1), ('a2', 6, 1), ('kk2', 6, 1), ('gx', 6, 1), ('R2', 15, 1), ('kF', 7, 1), ('dF', 34, 1), ('r3', 6, 0), ('r4', 6, 0), ('r5', 6, 0), ('h1', 6, 0), ('h2', 6, 0), ('h3', 6, 0), ('dX', 13, 1)]
def rnd(x, e, d):
    x = Q(x) * 10**e; return x.numerator // x.denominator if d < 0 else (-((-x.numerator) // x.denominator) if d > 0 else round(x))
def root_up(x, n, e):
    """smallest k / 10^e with (k / 10^e)^n >= x"""
    k = int(float(x) ** (1 / n) * 10**e); k = max(k - 10**max(0, len(str(k)) - 12), 0); s = max(1, 10**max(0, len(str(k)) - 8)); k -= k % s
    while Q(k, 10**e)**n < x: k += s
    return Q(k, 10**e)
def check(r):
    """replica of Row.OK; returns the list of (name, lhs, rhs)"""
    g = lambda n: r[n]; c = []; le = lambda n, a, b: c.append((n, a, b))
    l0, l1, A1, A3, A4, Ak, d1 = map(g, ('l0', 'l1', 'A1', 'A3', 'A4', 'Ak', 'd1'))
    le('l0', Q(444), l0); le('l01', l0, l1); le('l1', l1, Q(371000)); le('gk', g('gk'), Q(19, 10)); le('m1', g('m'), Q(1))
    for n, _, _ in F: le('0' + n, Q(0), r[n])
    for n in ('s', 's5', 't', 'y0', 'y1', 'q1', 'r3', 'r4', 'r5', 'h1', 'h2', 'h3'): assert r[n] > 0
    le('z1', Q(268, 10), A1 * l0**2); le('z3', Q(66), A3 * l0**3); le('z4', Q(1200), (A4 - Ak) * l0**4); le('zd', Q(216, 100), d1 * l0)
    mu, Lb, uk = map(g, ('mu', 'Lb', 'uk')); kap = Q(189, 10) / l1
    le('mu', (2 / l0 * qA0**2 + 2 * qA0 * qA1)**2 * l1**5, Elo * mu**4); le('Lb', Ehi * (mu + 1000 * qde)**4, Lb**4 * l0**5)
    le('uk', CU1**2 * (l1 * (1 + qW))**5, Elo * (1 + (l0 * (1 - qW))**2 / 64)**3 * uk**4); w = Q(999, 10000)
    le('sl1', CU1**2 * 64**3 * l1**3, Elo * w * Q(11, 10000)**4); le('sl2', CU2**2 * 64**5 * l1**3, Elo * w**5 * Q(5, 2)**4); le('sl3', CU3**2 * 64**7 * l1**3, Elo * w**9 * Q(7000)**4)
    le('pos', qde + mu, kap * (qW / 2 * l0)); assert qde + mu < kap * (qW / 2 * l0)
    # level 0
    s, s5, t, y0, y1, q1 = map(g, ('s', 's5', 't', 'y0', 'y1', 'q1')); kz, K3, K3z, e1, e2, H0, H1, H2, gk, m, rm, f, s1, s2 = map(g, ('kz', 'K3', 'K3z', 'e1', 'e2', 'H0', 'H1', 'H2', 'gk', 'm', 'rm', 'f', 's1', 's2'))
    Gm = 10 * gk * qA0; q = Q(7, 10) + 2 * d1; L0, L1 = Q(101, 100) * (2 / l0 + t), Q(101, 100) / t
    G0 = A1 * s / 4 + A3 / 2 + A4 + kz * K3z / s5; G1 = A1 + A3 / 2; G2 = A1 / (4 * s); F0 = 10 * gk * Q(69, 10) * qA0 / 2; cn = Q(561, 100) * m + m**2 / 3; F1 = cn * (1 + q / 2) + rm / 2
    Pp = 40 * (2 * e1**2) + 2 * G0 + kz * (2 * K3 + K3z * s5) + 3 * F0 + cn * q / 2 + rm / 2; Rr = 2 * G1 + 3 * F1; L = 40 * (2 * e2**2) + 2 * H0**2 * (G0 + F0) + 2 * H1**2 * (G1 + F1) + 2 * H2**2 * G2; t2 = s2 + f + d1 * s1; R1 = Rr + L * L1 + y1
    le('P', Pp + L * L0 + y0 + R1 * (Q(27, 100) + 1 / (2 * q1)), Q(1, 50)); le('Q', 2 * G2 + R1 * (q1 / 2), Q(1, 40)); le('Phi', s1**2 / (4 * y1) + t2**2 / (4 * y0) + L * qdl, Q(412, 10**28))
    kF, dF = g('kF'), g('dF'); FK = [(3 + 2 * H1**2 * L1) / 2, (3 + 2 * H1**2 * L1) * (Q(1, 2) + Q(27, 100)) + 2 * H1**2 * L0, 3 + H2**2 * L1, 2 * H2**2 * (L0 + L1 * (Q(1, 2) + Q(27, 100)))]; FD = [2 * H1**2 * qdl, 2 * H2**2 * qdl]
    for v in FK: le('kF', v, kF)
    for v in FD: le('dF', v, dF)
    # level 4
    r3, r4, r5, h1, h2, h3 = map(g, ('r3', 'r4', 'r5', 'h1', 'h2', 'h3')); g1, g2, g3, g4, a2, kk2, gx, R2, j1, j2 = map(g, ('g1', 'g2', 'g3', 'g4', 'a2', 'kk2', 'gx', 'R2', 'j1', 'j2')); p1, p2, S3, S4, S5, n = Q(29, 10), Q(73, 10), Q(94, 100), Q(3, 2), Q(22, 10), Q(9, 20)
    E5 = 1 / r5; F5 = (r5 + S3 + S4 + S5) * (r5 + S4 + S5) * (r5 + S5); E4 = E5 / r4; F4 = F5 / r4 + (r4 + S3 + S4) * (r4 + S4); E3 = E4 / r3; F3 = F4 / r3 + (r3 + S3); uD = 1 + 2 * p1 * E5 + p2 * E4; uF = 2 * p1 * F5 + p2 * F4
    hD = g4 * E4 + g3 * E3; hF = g4 * F4 + g3 * F3 + (g2 + kk2 * (j1 + j2)) + g1
    cDD = p2 * E5**2 + p2 * E4 + uD * hD + 3 * a2 * (E4 * E3) + n * E4**2
    cDF = 2 * p2 * E5 * F5 + p2 * F4 + uD * hF + uF * hD + 2 * a2 * (E5 + p1 * E4) + 3 * a2 * (E4 * F3 + F4 * E3) + 2 * n * E4 * F4
    cFF = p2 * F5**2 + uF * hF + 2 * a2 * (F5 + p1 * F4) + 3 * a2 * (F4 * F3) + n * F4**2; Kf = cDF**2 / (4 * h1) + cFF + h3 * uF**2; Ks = uD**2 / (4 * h2) + 1 / (4 * h3)
    le('hD', cDD + h1 + h2, Q(1)); le('hC', Kf * kF + (10 * gk * gx)**2 / (2 * Q(1, 10)), Q(24 * 10**9)); le('hB', Kf * kF, Q(24 * 10**9)); le('hPhi', Kf * dF + 2 * Ks * R2**2, Q(7, 10**15))
    le('damp', Q(7, 2) * (g('dX') + Gm) + (Q(121, 100) * rm + 20 * Gm) / 2, Q(1, 100)); le('cut', rm + Gm * (Q(19, 10) * l1), Q(1, 100)); return c, (FK, FD)
rows, rep = [], []
for i in range(2, 181):
    d, n = C1[i], R[i]; nm = {k: q_(v) for k, v in d['norms'].items()}; G = {k: Q(v) for k, v in n['Gx'].items()}; l0, l1 = map(q_, d['l']); pad = 1 + Q(1, 10**8); r = {}
    Y = [Q(v) for v in n['Y']]; y = [Q(v) for v in n['young']]; dx = {k: Q(v) for k, v in n['Dx'].items()}
    raw = dict(l0=l0, l1=l1, A1=Q(268, 10) / l0**2, A3=Q(66) / l0**3, Ak=q_(d['zone']['A4']), d1=Q(216, 100) / l0, kz=nm['kz'], K3=nm['K3'], K3z=nm['K3z'], e1=nm['e1'], e2=nm['e2'] * pad, H0=nm['H0'] * pad, H1=nm['H1'] * pad, H2=nm['H2'] * pad, gk=nm['xk'], kw=nm['kw'],
      s1=q_(C3[i]['n1']), s2=q_(C3[i]['n2']), m=Q(n['mx']), rm=Q(n['rmx']), f=Q(n['f']), s=Y[0], s5=Y[1], t=Y[2], y0=Y[3], y1=Y[4], q1=Y[5], j1=2 * nm['dk'], j2=Q(n['q2x']), g1=G['g1'], g2=G['g2'], g3=G['g3'], g4=G['g4'], a2=G['a2'], kk2=G['kk2'], gx=G['gx'], R2=G['R2'],
      r3=y[0], r4=y[1], r5=y[2], h1=y[3], h2=y[4], h3=y[5], dX=dx['X'])
    SC = {n_: (e, s_) for n_, e, s_ in F}; rd = lambda k, v: Q(rnd(v, *SC[k]), 10**SC[k][0])
    for k, v in raw.items(): r[k] = rd(k, v)
    r['A4'] = rd('A4', r['Ak'] + Q(1200) / r['l0']**4); L0, L1 = r['l0'], r['l1']
    r['mu'] = root_up((2 / L0 * qA0**2 + 2 * qA0 * qA1)**2 * L1**5 / Elo, 4, 20); r['Lb'] = root_up(Ehi * (r['mu'] + 1000 * qde)**4 / L0**5, 4, 24)
    r['uk'] = root_up(CU1**2 * (L1 * (1 + qW))**5 / (Elo * (1 + (L0 * (1 - qW))**2 / 64)**3), 4, 16); r['kF'] = r['dF'] = Q(1)
    _, (FK, FD) = check(r); r['kF'] = rd('kF', max(FK)); r['dF'] = rd('dF', max(FD)); c, _ = check(r); bad = [(n_, float(a), float(b)) for n_, a, b in c if not a <= b]
    if not r['uk'] <= Q(1, 10) / L1: bad.append(('kappa: 18.9/l1 + uk <= 19/l1', float(r['uk']), float(Q(1, 10) / L1)))          # with l |th'| >= 19 near l (c1.py `lk`)
    rows.append([rnd(r[n_], e, s_) for n_, e, s_ in F]); room = {n_: float(b / a) for n_, a, b in c if a > 0 and not n_.startswith('0')}; rep.append(dict(slab=i, bad=bad, room={k: '%.4f' % v for k, v in room.items()}))
ok = not any(x['bad'] for x in rep); worst = {k: min((float(x['room'][k]), x['slab']) for x in rep) for k in rep[0]['room']}
json.dump(dict(cert='rows of P2W2/RowData.lean', ok=ok, scales=[(n_, e) for n_, e, _ in F], worst=worst, rows=rows, rep=rep), open(sys.argv[1], 'w'), indent=0); print('ok', ok, worst); [print(x['slab'], x['bad']) for x in rep if x['bad']]
if '--lean' in sys.argv:
    D = sys.argv[sys.argv.index('--lean') + 1]; names = [n_ for n_, _, _ in F]
    o = '''import CWFlow.Hairclip.P2W2.Row

/-!
# P2W2: the rational numbers of the 179 slabs (generated by `TAKEOVER/WITN2/scripts/rows.py`)

One line per slab (slabs `2, …, 180`): integers; `Row.of` divides them by a fixed power of ten per field.  `rows_ok`: the arithmetic of every slab, evaluated by the kernel.
-/

namespace CWFlow.Hairclip.P2W2

/-- The row from its integers. -/
def Row.of (v : List ℕ) : Row where
''' + '\n'.join(f'  {n_} := ((v.getD {k} 0 : ℕ) : ℚ) / 10 ^ {e}' for k, (n_, e, _) in enumerate(F)) + '''

'''
    K = 30; parts = [rows[a:a + K] for a in range(0, 179, K)]
    for p, ch in enumerate(parts): o += f'def rowD{p} : List (List ℕ) := [\n' + ',\n'.join('  [' + ', '.join(map(str, v)) + ']' for v in ch) + ']\n\n'
    for p in range(len(parts)): o += f'theorem rowD{p}_ok : ∀ v ∈ rowD{p}, (Row.of v).OK := by decide +kernel\n'
    o += '\n/-- All rows; index `i` = slab `i + 2`. -/\ndef rowD : List (List ℕ) := ' + ' ++ ('.join(f'rowD{p}' for p in range(len(parts))) + ')' * (len(parts) - 1) + '\n'
    o += '''theorem rowD_length : rowD.length = 179 := by decide +kernel
/-- The numbers of slab `i + 2`. -/
def rowAt (i : ℕ) : Row := Row.of (rowD.getD i [])

theorem rows_ok {i : ℕ} (hi : i < 179) : (rowAt i).OK := by
  have h : i < rowD.length := by rw [rowD_length]; exact hi
  have m : rowD.getD i [] ∈ rowD := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h
  unfold rowAt
  generalize rowD.getD i [] = v at m
  simp only [rowD, List.mem_append] at m
''' + '  rcases m with ' + ' | '.join('m' for _ in parts) + '\n' + '\n'.join(f'  · exact rowD{p}_ok v m' for p in range(len(parts))) + '''

/-- info: 'CWFlow.Hairclip.P2W2.rows_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rows_ok

end CWFlow.Hairclip.P2W2
'''
    open(os.path.join(D, 'RowData.lean'), 'w', encoding='utf-8', newline='\n').write(o)
