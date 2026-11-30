#!/usr/bin/env python3
"""WP-21-S fidelity check (float, not a proof): translate the Lean definitions of EIS/Expr.lean (as printed fully
parenthesised in logs/raw_Print_<run>.log) to Python, evaluate them with the literals of EIS/Const.lean at random
nonnegative states, and compare with the verifier's own functions `_ei_v4` (I0, I2) and `L_list` (L0, L2) of
step3nl_v4c/verifier/rhs_iv.py, evaluated at point intervals in the production environment (run_v4c.sh).
Read-only on the verifier (PYTHONDONTWRITEBYTECODE=1).  usage: python3 -B fidelity_eval.py logs/raw_Print_1.log"""
import os, sys, re, math, random, json
LOG = sys.argv[1]
ENV = dict(PYTHONHASHSEED='0', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6',
           DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20')
os.environ.update(ENV); sys.dont_write_bytecode = True
VER = '/home/claude/s1spec/step3nl_v4c/verifier'
sys.path.insert(0, VER); os.chdir(VER)
import numpy as np
import constants as K, rhs_iv as R
from ival import P as IP, mx as imx, sqrt as isqrt
# ---------------- Lean literals of eiC
CONST = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS/Const.lean'
C = {}
for ln in open(CONST):
    m = re.match(r'\s+(\w+) := ([0-9.eE+-]+)\s+--', ln)
    if m: C[m.group(1)] = float(m.group(2))
# ---------------- translate printed Lean defs to Python
src = open(LOG).read()
blocks = re.findall(r'def CWFlow\.Hairclip\.EIS\.(\w+) : [^\n]*:=\nfun ([\w ]+) =>\s*((?:.|\n)*?)(?=\ndef |\n==|\Z)', src)
NAMES = {b[0] for b in blocks}
TOK = re.compile(r'\s*(√|\d+\.\d+(?:e[+-]?\d+)?|\d+|[A-Za-z_][\w.]*|\*\*|[()+\-*/^])')
def tokenize(s):
    s = s.strip(); out = []; i = 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise ValueError(s[i:i + 30])
        out.append(m.group(1)); i = m.end()
        while i < len(s) and s[i].isspace(): i += 1
    return out
class Ps:
    def __init__(s, t): s.t = t; s.i = 0
    def peek(s): return s.t[s.i] if s.i < len(s.t) else None
    def nxt(s): s.i += 1; return s.t[s.i - 1]
    def expr(s, minp=0):
        PREC = {'+': 1, '-': 1, '*': 2, '/': 2, '^': 4}
        lhs = s.unary()
        while s.peek() in PREC and PREC[s.peek()] >= minp:
            op = s.nxt(); p = PREC[op]
            rhs = s.expr(p if op == '^' else p + 1)
            lhs = f"({lhs} {'**' if op == '^' else op} {rhs})"
        return lhs
    def unary(s):
        if s.peek() == '-': s.nxt(); return f"(-{s.unary()})"
        return s.app()
    def atom(s):
        t = s.nxt()
        if t == '(': e = s.expr(); assert s.nxt() == ')'; return e
        if t == '√': return f"math.sqrt({s.atom()})"
        if re.match(r'\d', t): return t
        if t.startswith(('C.', 'N.', 'P.')): return f"{t[0]}['{t[2:]}']"
        return t
    def app(s):
        if s.peek() in NAMES or s.peek() in ('max', 'Qs'):
            f = s.nxt(); args = []
            while s.peek() is not None and s.peek() not in ('+', '-', '*', '/', '^', ')'):
                args.append(s.atom())
            return f"{f}({', '.join(args)})"
        return s.atom()
NS = {'math': math, 'max': max}
for name, args, body in blocks:
    if name in ('ModBounds', 'wRHS1', 'vtau', 'D2v', 'pair0', 'pair2', 'orRest', 'K0OR', 'K2OR', 'supsV',
                'EI_hair_statement', 'interp_statement', 'derivedSups_statement', 'I3p'): continue
    py = Ps(tokenize(body)).expr()
    exec(f"def {name}({', '.join(args.split())}): return {py}", NS)
# Qs is not printed: N -> (A + W1 + B)^2
NS['Qs'] = lambda N: (N['A'] + N['W1'] + N['B']) ** 2
for n in ('ABx', 'BTx'):
    pass
# ---------------- verifier side
c = R.consts()
def pt(x): x = np.float64(x); return IP(x, x)
def hi(p): return float(np.max(p.hi))
random.seed(1); worst = {}
for trial in range(300):
    r = lambda lo, hi_: 10 ** random.uniform(math.log10(lo), math.log10(hi_))
    al = r(1e-6, 2.4e-4); A = r(1e-9, 1e-4); B = r(1e-9, 1e-4); D4 = r(1e-9, 1e-3); V0 = r(1e-9, 1e-4); V2 = r(1e-9, 1e-3); V4 = r(1e-9, 1e-2)
    W1 = r(1e-9, 1e-4); W3 = r(1e-9, 1e-3); V1 = r(1e-9, 1e-4); V3 = r(1e-9, 1e-3)
    mid = tuple(pt(r(1e-8, 1e-3)) for _ in range(3)); r12 = tuple(pt(r(1e-8, 1e-3)) for _ in range(3)); sr = tuple(pt(r(1e-8, 1e-3)) for _ in range(3))
    regS = {reg: (pt(r(1e-8, 1e-3)), pt(0), pt(0)) for reg in K.KREG}; regS["12<x<=16.25"] = r12
    sI1r = r(1e-8, 1e-2); sI2r = r(1e-8, 1e-2); q_ = A + W1 + B
    fnP = R.Fn(pt(al), c)
    I0v, I2v, _, _, _ = R._ei_v4(pt(al), pt(A), pt(B), pt(D4), pt(V0), pt(V2), pt(V4), pt(W1), pt(W3), pt(V1), pt(V3), mid, regS, sr,
                                 pt(sI1r), pt(sI2r), pt(q_), c, False, fnP)
    kd = dict(c.v4); kd['f572'] = c.cl['f572']; kd['t22'] = c.cl['t22']; kd['t12'] = c.cl['t12']
    for n_ in ('N3E2', 'NH2R', 'NF12', 'GABN', 'RA2', 'RB2', 'one'): kd[n_] = c.e0b[n_]
    Ll = {m: hi(cf) for cf, m in R.L_list(pt(al), kd, c.MU, c.MUEPSI, c.EPS)}
    mu, mueps = hi(c.MU), hi(c.MUEPSI)
    # Lean side: base sups from the same inputs (tier-1 parameters chosen as the verifier computes them)
    S2r = max(hi(mid[2]), hi(r12[2])); S1r = max(hi(mid[1]), hi(r12[1])); sw16 = hi(sr[0])
    S0s = hi(sr[0]) + math.sqrt(min(C['PHI34'], C['PHI34_c4'])) * V0
    supv2 = math.sqrt(V2 * (C['KW'] * (C['PSI1W'] * V2 + 2 * V3)))
    Sall34 = max(hi(regS[reg][0]) for reg in K.KREG)
    Pd = dict(S0r=0.0, S1r=S1r, S2r=S2r, sI1r=sI1r, sI2r=sI2r, sw16=sw16, S0s=S0s, supv2=supv2, Sall34=Sall34)
    Nd = dict(A=A, W1=W1, B=B, W3=W3, D4=D4, V0=V0, V1=V1, V2=V2, V3=V3, V4=V4)
    L0 = NS['L0'](C, al, Nd); L2 = NS['L2'](C, al, Nd); DVv = NS['DV'](C, Nd)
    pairs = dict(I0=(NS['I0'](C, al, Nd, Pd), hi(I0v)), I2=(NS['I2'](C, al, Nd, Pd), hi(I2v)),
                 L0=(mu * L0, Ll['V1'] + Ll['V0']), L2=(mueps * L2, Ll['V4'] + Ll['V3'] + Ll['V2']))
    # L2 against the list needs the DV split: compare coefficient c2 = L2 / DV with V4 entry / (mueps V4)
    for k_, (lv, vv) in pairs.items():
        if k_ in ('L0',):
            lv = mu * NS['FnW'](C, al) * V1 + mu * (NS['FnW'](C, al) * C['KAP'] + NS['ABc'](C, al) * al * C['NAB'] + NS['BTc'](C, al) * NS['np3'](C, al) + NS['ABc'](C, al) * C['NP12']) * V0
            vv = Ll['V1'] * V1 + Ll['V0'] * V0
            lv2 = mu * L0
            worst['L0_vs_text_form'] = max(worst.get('L0_vs_text_form', 0), abs(lv2 - lv) / max(abs(lv), 1e-300))
        if k_ == 'L2':
            vv = Ll['V4'] * V4 + Ll['V3'] * V3 + Ll['V2'] * V2
        rel = abs(lv - vv) / max(abs(vv), 1e-300)
        worst[k_] = max(worst.get(k_, 0.0), rel)
print(json.dumps(dict(trials=300, worst_rel_diff=worst, env=ENV, const_entries=len(C), defs_translated=sorted(n for n in NS if n not in ('math', 'max', '__builtins__'))), indent=1))
ok = all(v < 1e-9 for v in worst.values())
print('FIDELITY (float, 300 random states):', 'PASS' if ok else 'FAIL')

# ---------------- mode 2: random constants (every term O(1), so a dropped or misplaced term shows)
import csv
rows = list(csv.DictReader(open('/home/claude/s1spec/writeup/lean_wp/WP21S/logs/fields.tsv'), delimiter='\t'))
lean2key = {r['lean_field']: r['constants_v4_key'] for r in rows}
worst2 = {}
v4orig = dict(c.v4)
for trial in range(300):
    rnd = lambda: random.uniform(0.1, 10.0)
    C2 = {}
    for lf, key in lean2key.items():
        C2[lf] = rnd()
        if key != 'None': c.v4[key] = pt(C2[lf])
    c.v4['s1v32'] = pt(C2['S1V'] / 32); c.v4['s1v54'] = pt(C2['S1V'] / 54.75); c.v4['z35_48s0'] = pt(35 / 48 * C2['S0V'])
    c.v4['twoKWIR'] = pt(2 * C2['KWIR'])
    c.KW = pt(C2['KW']); c.PSI1W = pt(C2['PSI1W']); c.sqrtPHI34 = pt(math.sqrt(min(C2['PHI34'], C2['PHI34_c4'])))
    s = lambda: random.uniform(0.1, 3.0)
    al = random.uniform(1e-5, 2.4e-4); A, B, D4, V0, V2, V4, W1, W3, V1, V3 = (s() for _ in range(10))
    mid = tuple(pt(s()) for _ in range(3)); r12 = tuple(pt(s()) for _ in range(3)); sr = tuple(pt(s()) for _ in range(3))
    regS = {reg: (pt(s()), pt(0), pt(0)) for reg in K.KREG}; regS["12<x<=16.25"] = r12
    sI1r, sI2r = s(), s(); q_ = A + W1 + B
    fnP = c.v4['FN0'] * pt(al) + c.v4['FN1'] * pt(al * al) + c.v4['C3'] * pt(al ** 3)
    I0v, I2v, _, _, _ = R._ei_v4(pt(al), pt(A), pt(B), pt(D4), pt(V0), pt(V2), pt(V4), pt(W1), pt(W3), pt(V1), pt(V3), mid, regS, sr,
                                 pt(sI1r), pt(sI2r), pt(q_), c, False, fnP)
    kd = dict(c.v4); kd['f572'] = c.cl['f572']; kd['t22'] = c.cl['t22']; kd['t12'] = c.cl['t12']
    for n_ in ('N3E2', 'NH2R', 'NF12', 'GABN', 'RA2', 'RB2', 'one'): kd[n_] = c.e0b[n_]
    Ll = {m: hi(cf) for cf, m in R.L_list(pt(al), kd, pt(1.0), pt(1.0), c.EPS)}
    Pd = dict(S0r=0.0, S1r=max(hi(mid[1]), hi(r12[1])), S2r=max(hi(mid[2]), hi(r12[2])), sI1r=sI1r, sI2r=sI2r, sw16=hi(sr[0]),
              S0s=hi(sr[0]) + math.sqrt(min(C2['PHI34'], C2['PHI34_c4'])) * V0,
              supv2=math.sqrt(V2 * (C2['KW'] * (C2['PSI1W'] * V2 + 2 * V3))), Sall34=max(hi(regS[reg][0]) for reg in K.KREG))
    Nd = dict(A=A, W1=W1, B=B, W3=W3, D4=D4, V0=V0, V1=V1, V2=V2, V3=V3, V4=V4)
    cmp = dict(I0=(NS['I0'](C2, al, Nd, Pd), hi(I0v)), I2=(NS['I2'](C2, al, Nd, Pd), hi(I2v)),
               L0=(NS['L0'](C2, al, Nd), Ll['V1'] * V1 + Ll['V0'] * V0), L2=(NS['L2'](C2, al, Nd), Ll['V4'] * V4 + Ll['V3'] * V3 + Ll['V2'] * V2))
    for k_, (lv, vv) in cmp.items():
        worst2[k_] = max(worst2.get(k_, 0.0), abs(lv - vv) / max(abs(vv), 1e-300))
print('mode 2 (random constants, O(1) states), worst rel diff:', json.dumps(worst2))
print('FIDELITY mode 2:', 'PASS' if all(v < 1e-9 for v in worst2.values()) else 'FAIL')
