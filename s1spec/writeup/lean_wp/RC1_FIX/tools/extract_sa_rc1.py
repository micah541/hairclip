#!/usr/bin/env python3
"""WP-23-S extractor, RC1_FIX revision (from WP23S/tools/extract_sa.py):
  S-2: a plain JSON number is read as BOTH its decimal text and the exact binary double it denotes; the literal must be
       on the safe side of both (hi = max, lo = min), so the comparison is against the certificate's double.
  S-3: the 24 output literals of SAlit (gp, F2, Dsrc, Ds: 3 each; Ghat: 3; kappa_o: 9) are padded outward at relative
       PAD = 1e-9 (then 12 significant digits outward); kap02 keeps its 1e-20 (raw = 0).
  S-1: rows for the d_B0 sliver data of n1_chart (dB0_slivers.sup/W): the dR literals must cover the sliver sups
       (second clause), and new literals dWs0..3 for the sliver W-norms.
Output: ../consts_sa_rc1.json.
WP-23-S: read every constant of the Lemma S(A) statement files from its certificate, choose the Lean literal on the
safe side, check it in exact rational arithmetic, and run the closed-arithmetic leaf checks (rule values at the
literals against the display values the statements use).  Read-only on the certificates.

Output: ../consts_sa.json (rows), stdout table.  Run: python3 -I extract_sa.py
"""
import json, hashlib, os, re, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
getcontext().prec = 60

H = '/home/claude/'
C = 's1spec/writeup/lemmaU/bulk/fix13_v37chain/'
FA = C + 't2_A/out/A_interface.json'
FU = C + 't4_cert/out/U_cert_v36_pass2.json'
FN1 = C + 'n1/out/n1_chart_fin13v4c.json'
FRT = 's1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
FMS = 's1spec/step3nl_v4c/runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json'
FC4 = 's1spec/step3nl_v4c/v4cert/out/constants_v4.json'
MAN = H + 's1spec/step4/p2/out_v38/FINAL_manifest_v38.json'

def load(f):
    return json.load(open(H + f), parse_float=str, parse_int=str)

def get(o, path):
    if path in o if isinstance(o, dict) else False: return o[path]
    if isinstance(o, dict):
        for k in sorted(o, key=len, reverse=True):
            if path.startswith(k + '.'): return get(o[k], path[len(k) + 1:])
        return o[path]
    p, _, rest = path.partition('.')
    return get(o[int(p)], rest) if rest else o[int(p)]

NUM = r'[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?'
def interval(v):
    """certificate value -> (lo, hi, rawtext)"""
    if isinstance(v, dict) and 'arb' in v and isinstance(v['arb'], str):
        m = re.match(r'^\[\s*(%s)?\s*(?:\+/-\s*(%s))?\s*\]$' % (NUM, NUM), v['arb'])
        mid = Fr(m.group(1)) if m.group(1) else Fr(0); rad = Fr(m.group(2)) if m.group(2) else Fr(0)
        return mid - rad, mid + rad, (m.group(1) or '0')
    if isinstance(v, dict) and 'raw' in v:     # constants_v4 entry (RC1 S-2: text and exact double)
        a, b = Fr(v['raw']), Fr(float(v['raw']))
        return min(a, b), max(a, b), v['raw']
    a, b = Fr(v), Fr(float(v))          # RC1 S-2: decimal text and the exact double it denotes
    return min(a, b), max(a, b), v

def lit_round(x, up, sig=16):
    """decimal literal with <= sig significant digits, >= x (up) or <= x (down)"""
    if x == 0: return '0'
    d = Decimal(x.numerator) / Decimal(x.denominator)
    e = d.adjusted(); q = Decimal(1).scaleb(e - sig + 1)
    r = d.quantize(q, rounding='ROUND_CEILING' if up else 'ROUND_FLOOR')
    while (Fr(str(r)) < x) if up else (Fr(str(r)) > x):
        r = r + (q if up else -q)
    s = format(r.normalize(), 'E')               # m.mmmE+xx
    mant, ex = s.split('E'); ex = int(ex)
    if -4 <= ex <= 4:
        t = format(r.normalize(), 'f')
    else:
        t = '%se%d' % (mant, ex)
    assert (Fr(t) >= x) if up else (Fr(t) <= x), (t, x)
    return t

rows = []
PAD = Fr(1, 10**9)
OUTPUTS = set(['gp%d' % j for j in range(3)] + ['F2_%d' % j for j in range(3)] + ['Dsrc%d' % j for j in range(3)] + ['Ds%d' % j for j in range(3)]
              + ['G10', 'G20', 'G21'] + ['kap%d%d' % (j, k) for j in range(3) for k in range(3)])
def row(name, f, key, d, kind, lit=None, note=''):
    """d = 'up' (lit is an upper bound: lit >= hi) or 'down' (lit <= lo)"""
    o = load(f); lo, hi, raw = interval(get(o, key))
    if lit is None and name in OUTPUTS:      # RC1 S-3: outward pad 1e-9 relative, 12 digits outward
        lit = lit_round(hi * (1 + PAD) if d == 'up' else lo * (1 - PAD), d == 'up', sig=12)
        note = (note + '; ' if note else '') + 'RC1 S-3: padded outward by 1e-9 relative'
    if lit is None: lit = lit_round(hi if d == 'up' else lo, d == 'up')
    ok = (Fr(lit) >= hi) if d == 'up' else (Fr(lit) <= lo)
    rows.append(dict(name=name, file=f, key=key, raw=raw, lo=str(float(lo)), hi=str(float(hi)), lit=lit, dir=d, kind=kind, ok=ok, note=note,
                     slack=('%.3e' % float((Fr(lit) - hi) / hi if d == 'up' else (lo - Fr(lit)) / lo)) if (hi if d == 'up' else lo) != 0 else 'inf'))
    return Fr(lit)

L = {}
# ---- outputs of Prop. level / Theorem (A_interface, res.tight unless noted)
for j in range(3):
    L['gp%d' % j] = row('gp%d' % j, FA, 'res.tight.gp.%d' % j, 'down', 'c')
    L['F2_%d' % j] = row('F2_%d' % j, FA, 'res.tight.F2.%d' % j, 'up', 'c')
    L['Dsrc%d' % j] = row('Dsrc%d' % j, FA, 'res.tight.Dsrc.%d' % j, 'up', 'c')
for j in range(2):
    L['Ds%d' % j] = row('Ds%d' % j, FA, 'res.tight.B0.D_window_slope.%d' % j, 'up', 'c')
L['Ds2'] = row('Ds2', FA, 'res.tight.r2_export.window_data.D_window_slope', 'up', 'c')
L['Dc2'] = row('Dc2', FA, 'res.tight.r2_export.window_data.D_window_const', 'up', 'c', note='record only (D^c_2 <= D^src_2)')
for (j, k) in ((1, 0), (2, 0), (2, 1)):
    L['G%d%d' % (j, k)] = row('G%d%d' % (j, k), FA, 'interface28.Ghat_core.%d.%d' % (j, k), 'up', 'c')
for j in range(3):
    for k in range(3):
        nm = 'kap%d%d' % (j, k)
        L[nm] = row(nm, FA, 'res.tight.kappa_o.%d.%d' % (j, k), 'up', 'c', lit=('1e-20' if (j, k) == (0, 2) else None),
                    note=('stored as a denormal (arb [+/- 9.89e-324]); 1e-20 as in K6' if (j, k) == (0, 2) else ''))
L['kappaJ'] = row('kappaJ', FA, 'HJW.kappa_J', 'up', 'c', note='includes the absolute pad 1e-9 (v36cfg KJ_PAD)')
L['amin_c'] = row('amin_c', FA, 'res.tight.amin_c', 'down', 'c', note='Lean uses exact a_c = ((1+0.11^2)^2)^-1; record')
# ---- supersolution (Lemma U)
for j in range(3):
    L['EhU%d' % j] = row('EhU%d' % j, FU, 'supersolution.EA.%d' % j, 'up', 'c', note='record: chain value of the rule at the supersolution')
    L['N2_%d' % j] = row('N2_%d' % j, FU, 'supersolution.N2.%d' % j, 'up', 'c', note='outer data Nbar_k^2 at the supersolution (hypothesis level)')
for k in range(2):
    L['C0U%d' % k] = row('C0U%d' % k, FU, 'supersolution.C0.%d' % k, 'up', 'c', note='record')
    L['C1U%d' % k] = row('C1U%d' % k, FU, 'supersolution.C1.%d' % k, 'up', 'c', note='record; see finding F-1 (C1_rule)')
L['C0ref4_2'] = row('C0ref4_2', FA, 'res.tight.r2_export.C0_ref4', 'up', 'c', note='record')
L['C1ref4_2'] = row('C1ref4_2', FA, 'res.tight.r2_export.C1_ref4', 'up', 'c', note='record')
# ---- verifier inputs (hypotheses of Prop. level); literals = the strings the chain uses (v36cfg.verifier_inputs)
JS = {'V0sq': ('6.0245e-12', '3.4546e-18'), 'V1sq': ('8.4668e-12', '4.8551e-18'), 'V2sq': ('1.8738e-12', '1.0745e-18'), 'V4sq': ('6.2463e-8', '3.5818e-14')}
for m, k in ((0, 'V0sq'), (1, 'V1sq'), (2, 'V2sq'), (4, 'V4sq')):
    L['J%d' % m] = row('J%d' % m, FRT, 'unc.%s.const' % k, 'up', 'c', lit=JS[k][0])
    L['s%d' % m] = row('s%d' % m, FRT, 'unc.%s.slope_per_tau' % k, 'up', 'c', lit=JS[k][1])
L['peak'] = row('peak', FRT, 'sqrtL_max', 'up', 'c', lit='5.3085e-8')
L['abar'] = row('abar', FMS, '1.5e-4.sup_ab', 'up', 'c', note='RC1 S-2: outward decimal of the double 2.14039e-07 (was the display 2.14039e-7, sub-ulp below)')
L['betabar'] = row('betabar', FMS, '1.5e-4.sup_beta', 'up', 'c', note='RC1 S-2: outward decimal of the double 2.35488e-09 (was the display, sub-ulp below)')
L['sI1'] = row('sI1', FMS, '1.5e-4.sI1', 'up', 'c', lit='0.001161', note='chain: _up4 (assembly_rep.margins)')
L['M1ver'] = row('M1ver', FMS, '1.5e-4.M1', 'up', 'c', lit='0.4329', note='= 28 sI2; chain: _up4')
L['c1W'] = row('c1W', FC4, 'constants.C1W', 'up', 'c', lit='0.8477000000000001')
# ---- chart link (n1_chart, doubles written outward-rounded by n1_chart.py)
for k in range(4):
    L['chiR%d' % k] = row('chiR%d' % k, FN1, 'ramp.sup_add.%d' % k, 'up', 'c')
    L['XR%d' % k] = row('XR%d' % k, FN1, 'ramp.X_W.%d' % k, 'up', 'c')
    L['chiC%d' % k] = row('chiC%d' % k, FN1, 'core.sup_add.%d' % k, 'up', 'c')
    L['XC%d' % k] = row('XC%d' % k, FN1, 'core.E.%d' % k, 'up', 'c')
for nm, key in (('b22R', 'ramp.beta22'), ('b32R', 'ramp.beta32'), ('b33R', 'ramp.beta33'), ('db22R', 'ramp.Dbeta22'), ('epsR', 'ramp.eps'),
                ('eR', 'ramp.e'), ('rhoR', 'ramp.rho_meas'), ('b22C', 'core.beta22'), ('b3C', 'core.beta3'), ('eC', 'core.e'), ('rhoC', 'core.rho_meas')):
    L[nm] = row(nm, FN1, key, 'up', 'c')
# ---- profile difference d (A_interface B0, from b0_dprof)
FB0 = 's1spec/step4/p2/out_v33/b0_dprof.json'     # d alone (A_interface B0.sup_ramp adds the chart sups; not used here)
for k in range(4):
    L['dR%d' % k] = row('dR%d' % k, FB0, 'at_alpha_1.sup_14_28.%d' % k, 'up', 'c')
    L['dC%d' % k] = row('dC%d' % k, FB0, 'at_alpha_1.sup_28_60.%d' % k, 'up', 'c')
    L['dW%d' % k] = row('dW%d' % k, FB0, 'at_alpha_1.W_ramp_14_28.%d' % k, 'up', 'c')
# RC1 S-1: d on the ramp end slivers [14 - 2^-19, 14], [28, 28 + 2^-19] (n1_chart dB0_slivers; assembly_rep.py:82, 88)
for k in range(4):
    row('dRsl%d' % k, FN1, 'dB0_slivers.sup.%d' % k, 'up', 'c', lit=rows[[x['name'] for x in rows].index('dR%d' % k)]['lit'],
        note='second clause of dR%d: the same literal covers the sliver sup' % k)
    L['dWs%d' % k] = row('dWs%d' % k, FN1, 'dB0_slivers.W.%d' % k, 'up', 'c', note='sliver part of the W-norm (added to dW%d)' % k)

# ---------------------------------------------------------------- closed arithmetic at the literals (leaf checks)
def sqrt_up(x, p=Fr(1, 10**40)):
    d = Decimal(x.numerator) / Decimal(x.denominator); r = Fr(str(d.sqrt())) + p
    assert r * r >= x; return r
def sqrt_lo(x, p=Fr(1, 10**40)):
    d = Decimal(x.numerator) / Decimal(x.denominator); r = max(Fr(0), Fr(str(d.sqrt())) - p)
    assert r * r <= x; return r
ac = 1 / (1 + Fr(11, 100) ** 2) ** 2
r = [Fr(1249, 1000), Fr(1249, 1000), Fr(1, 1000)]
gp = [L['gp%d' % j] for j in range(3)]; F2 = [L['F2_%d' % j] for j in range(3)]; Dsrc = [L['Dsrc%d' % j] for j in range(3)]
Ds = [L['Ds%d' % j] for j in range(3)]
G = {(1, 0): L['G10'], (2, 0): L['G20'], (2, 1): L['G21']}
kap = [[L['kap%d%d' % (j, k)] for k in range(3)] for j in range(3)]
HO = [Fr('1e-8') + Fr('1e-6'), Fr('1e-6') + Fr('5e-6'), Fr('1e-3') + Fr('1e-5')]
e28 = Fr(1, 28 ** 4)
def rule(N2):
    E = []
    for j in range(3):
        coup = sum((G[(j, k)] * e28 * E[k] for k in range(j)), Fr(0))
        oh = sum((kap[j][k] * N2[k] for k in range(3)), Fr(0))
        A = HO[j] + Dsrc[j] + (coup + oh) / gp[j]
        Fg2 = F2[j] / gp[j] ** 2
        E.append(A + 2 * Fg2 + 2 * sqrt_up(Fg2) * sqrt_up(A + Fg2))
    C0 = [(E[k] + Dsrc[k]) / (r[k] * ac) for k in range(3)]
    C1 = [(2 * F2[k] / gp[k] + sum((G[(k, i)] * e28 * E[i] for i in range(k)), Fr(0)) + sum((kap[k][i] * N2[i] for i in range(3)), Fr(0)) + Ds[k]) / (r[k] * ac)
          for k in range(3)]
    return E, C0, C1
N2s = [L['N2_%d' % k] for k in range(3)]
N2r4 = [4 * Fr('0.1'), 4 * Fr('0.2'), 4 * Fr('5.0')]
E, C0, C1 = rule(N2s)
E4, C04, C14 = rule(N2r4)
DISP = dict(Eh=['1.2004e-6', '1.0442e-4', '0.056789'], C0=['1.1328e-6', '1.6626e-4'], C1=['1.5226e-9', '5.5258e-8'], C0_2='116.3593', C1_2='0.2605999')
leaf = []
def chk(name, val, lim):
    leaf.append(dict(name=name, value='%.12e' % float(val), limit=lim, ok=val <= Fr(lim), ratio='%.9f' % float(Fr(lim) / val if val else 0)))
for j in range(3): chk('Eh%d (rule at literals, N2 = supersolution)' % j, E[j], DISP['Eh'][j])
for k in range(2):
    chk('C0_%d (supersolution)' % k, C0[k], DISP['C0'][k]); chk('C1_%d (supersolution)' % k, C1[k], DISP['C1'][k])
chk('C0_2 (N2 = 4 N2ref)', C04[2], DISP['C0_2']); chk('C1_2 (N2 = 4 N2ref)', C14[2], DISP['C1_2'])
chk('N2_k <= 4 N2ref, k=0', N2s[0], '0.4'); chk('N2_k <= 4 N2ref, k=1', N2s[1], '0.8'); chk('N2_k <= 4 N2ref, k=2', N2s[2], '20.0')
# core sups (Theorem (c), Lemma z1) at the display Eh, against the B2' thresholds
Ehd = [Fr(x) for x in DISP['Eh']]
ell_lo = Fr(str((Decimal(60) / Decimal(28)).ln())) - Fr(1, 10**40)
Eu = [Fr(60, 28) * e for e in Ehd]
S0 = sqrt_up(Eu[0] / ell_lo + 2 * sqrt_up(Eu[0] * Eu[1])); S1 = sqrt_up(Eu[1] / ell_lo + 2 * sqrt_up(Eu[1] * (Eu[1] + Eu[2])))
p_ = Fr(5123, 5000); a1 = Fr(3, 20000); cU_ = Fr(816, 625)
U60 = cU_ * a1 * Fr(str(Decimal(60) ** (Decimal(5123) / Decimal(5000)))) * (1 + Fr(1, 10**30))
ext1 = sqrt_up(L['eC'] * Ehd[2] / 27)
chk('S0core(Eh) + sup_core|d| < 0.0153 (B2 s0)', S0 + L['dC0'], '0.0153')
chk('S1core(Eh) + sup|Dd| + chi1 + ext1 < 0.6 (B2 s1)', S1 + L['dC1'] + L['chiC1'] + ext1, '0.6')
chk('sup U + S0core < 0.11 (B2 f0)', U60 + S0, '0.11')
chk('p sup U + S1core < 0.52 (B2 f1)', p_ * U60 + S1, '0.52')
chk('Lemma z1: sqrt2 S1core(Eh) < 0.148', sqrt_up(2) * S1, '0.148')
U28 = cU_ * a1 * Fr(str(Decimal(28) ** (Decimal(5123) / Decimal(5000)))) * (1 + Fr(1, 10**30))
ws = Fr(1, 2**19)
chk('ramp |f|: sI1 + U(28) + sup|d| + chi0 < 1/20', L['sI1'] + U28 + L['dR0'] + L['chiR0'], '0.05')
chk('ramp |z0|: sI1 + sup|d| + chi0 < 1/50', L['sI1'] + L['dR0'] + L['chiR0'], '0.02')
chk('ramp |z1|: M1ver(28+2^-19)/28 + sup|Dd| + chi1 < 0.52', L['M1ver'] * (28 + ws) / 28 + L['dR1'] + L['chiR1'], '0.52')
chk('ramp |y f_y|: same + pU(28) < 0.52', L['M1ver'] * (28 + ws) / 28 + L['dR1'] + L['chiR1'] + p_ * U28, '0.52')
# rule at the literals against the chain's own values (they differ only by the literal roundings)
cmpU = [dict(name='Eh%d' % j, rule_at_lit=float(E[j]), chain=float(L['EhU%d' % j]), rel=float((E[j] - L['EhU%d' % j]) / L['EhU%d' % j])) for j in range(3)]
cmpU += [dict(name='C0_%d' % k, rule_at_lit=float(C0[k]), chain=float(L['C0U%d' % k]), rel=float((C0[k] - L['C0U%d' % k]) / L['C0U%d' % k])) for k in range(2)]
cmpU += [dict(name='C1_%d' % k, rule_at_lit=float(C1[k]), chain=float(L['C1U%d' % k]), rel=float((C1[k] - L['C1U%d' % k]) / L['C1U%d' % k])) for k in range(2)]
cmpU += [dict(name='C0_2@4ref', rule_at_lit=float(C04[2]), chain=float(L['C0ref4_2']), rel=float((C04[2] - L['C0ref4_2']) / L['C0ref4_2'])),
         dict(name='C1_2@4ref', rule_at_lit=float(C14[2]), chain=float(L['C1ref4_2']), rel=float((C14[2] - L['C1ref4_2']) / L['C1ref4_2']))]

# ---------------------------------------------------------------- finding F-1: C1_rule = C1_0 + o/(r a_c) misses the N2-dependence of chat_k
A = load(FA)['res']['tight']
def hi(v): return interval(v)[1]
def lo(v): return interval(v)[0]
EA0 = [lo(A['EA0'][j]) for j in range(3)]                    # E at N2 = 0 (lower end: the missing amount is >= this estimate)
EUs = [lo(load(FU)['supersolution']['EA'][j]) for j in range(3)]
G10lo = lo(load(FA)['interface28']['Ghat_core'][1][0])
acl = lo(A['amin_c'])
miss1 = G10lo * e28 * (EUs[0] - EA0[0]) / (r[1] * ac)      # exact a_c (smaller denominator-> use ac; amin_c <= ac)
F1 = dict(missing_C1_1_lower_bound=float(miss1), C1U1=float(L['C1U1']), rel=float(miss1 / L['C1U1']),
          C1U1_plus_missing=float(L['C1U1'] + miss1), display='5.5258e-8', display_covers=(L['C1U1'] + miss1 * 2 <= Fr('5.5258e-8')))

# ---------------------------------------------------------------- pins
mtxt = open(MAN).read().lower()
files = sorted({x['file'] for x in rows})
pins = {f: (hashlib.sha256(open(H + f, 'rb').read()).hexdigest(), hashlib.sha256(open(H + f, 'rb').read()).hexdigest() in mtxt) for f in files}
out = dict(rows=rows, leaf=leaf, cmp_rule_vs_chain=cmpU, finding_F1=F1, pins={f: dict(sha256=h, pinned_v38=p) for f, (h, p) in pins.items()},
           all_rows_ok=all(x['ok'] for x in rows), all_leaf_ok=all(x['ok'] for x in leaf))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'consts_sa_rc1.json'), 'w'), indent=1)
for x in rows: print('%-10s %-5s %-4s lit=%-24s raw=%-26s %s  %s' % (x['name'], x['dir'], x['kind'], x['lit'], x['raw'], 'OK' if x['ok'] else 'FAIL', x['key']))
print()
for x in leaf: print('LEAF %-45s %s <= %s  %s  x%s' % (x['name'], x['value'], x['limit'], 'OK' if x['ok'] else 'FAIL', x['ratio']))
print()
for x in cmpU: print('CMP  %-10s rule@lit %.12e chain %.12e rel %+.3e' % (x['name'], x['rule_at_lit'], x['chain'], x['rel']))
print('\nF-1', F1)
for f, (h, p) in pins.items(): print('PIN', p, h[:16], f)
print('\nall_rows_ok', out['all_rows_ok'], 'all_leaf_ok', out['all_leaf_ok'])
