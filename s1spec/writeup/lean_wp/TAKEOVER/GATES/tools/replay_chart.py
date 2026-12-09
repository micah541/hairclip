#!/usr/bin/env python3
"""Gate A0, part 2: arb replay (outward rounding, 128 bits as the certificate) of the chart literals the Lean will consume
(SA/Consts.lean chiR*, XR*, b22R, b32R, b33R, db22R, epsR, eR, rhoR, chiC0, chiC1, eC; chart4_shell shell data for the A5 shell fields)
on the n1_chart / chart4_shell cells, with three box variants:
  n1     -- exactly the certificate's boxes (raw verifier doubles of rate_table_fin13v4c_a0.00015.json: |w| <= max(far_w, S_ramp),
            |w'| <= max(sI1, S_ramp), |w''| <= sI2; |alpha| <= 1.5e-4) -> must reproduce the literals;
  lean4  -- the boxes as the committed Lean literals would state them (SA.sI1 = 0.001161, |w''| <= SA.M1ver/28 = 0.4329/28,
            |w| <= 7.476e-4 = 4-digit up of S_ramp; no Lean literal exists for it) -> room of each literal under 4-digit boxes;
  members-- what the members alone give on the ramp/core (B1cBox.d2a / w34 / w60: |w| <= 0.01 (ramp), 0.5 (core), |w'| <= 0.01 / 0.02;
            |w''| <= sI2 kept) -> shows whether the chart literals can be fed by members (they cannot: e, eps blow up).
The evaluated expressions are the certificate's (s, e0, delta-jets, u0, b) form, copied from n1_chart.py / chart4_shell.py; gen_chart.py
proves (exactly) that they equal the Lean-atom form Top^k Fx - D^k b.  Shell (alpha <= 2.5e-4, |w| <= 1/2, |w'| <= S0V, |w''| <= S1V/54.75)
boxes are all member-produced (B1cBox.alpha, .w60, Be0, MemB2.s1) and are replayed as such.
Output: GATES/out/replay_chart.json (and replay_chart_<variant>.json for the non-default variants)."""
import sys, os, json, math, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcommon as G
from fractions import Fraction as Fr
sys.path.insert(0, '/home/claude/s1spec/step4/p2/t9h'); sys.path.insert(0, '/home/claude/s1spec/step3nl/agent_int/v3'); sys.path.insert(0, '/home/claude/s1spec/step3nl')
sys.path.insert(0, '/home/claude/s1spec/step3')
import sympy as sp
from flint import arb, ctx
import s1chart
import hstail as HT
import lintail2 as LT
import c4fun as C4
ctx.prec = 128
T0 = time.time()
VAR = os.environ.get('CHART_BOX', 'n1'); assert VAR in ('n1', 'lean4', 'members'), VAR
NOTREP = None
rss = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
CHK = {}


def ok(name, val):
    CHK[name] = bool(val); print('%-100s %s (%.0fs, %d MB)' % (name, bool(val), time.time() - T0, rss()), flush=True); assert val, name


UPf = lambda v: math.nextafter(float(abs(v).upper()), math.inf)
UPd = lambda x: math.nextafter(float(x), math.inf)
STIP = s1chart.SIG_TIP
P = arb('1.0246'); C13 = arb('1.3056'); AL1 = arb('1.5e-4'); AL2 = arb('2.5e-4')
X0 = arb('2.2490776515').union(-STIP)
WS = arb(2) ** -19
RT = '/home/claude/s1spec/step3nl_v4c/runs/P/rate_table_fin13v4c_a0.00015.json'
N1J = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/out/n1_chart_fin13v4c.json'
C4J = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json'
L_CONSTS = os.path.join(G.LEAN, 'SA/Consts.lean')
V = json.load(open(RT)); assert V['alpha1'] == 0.00015
FM = V['far_max']; SR = V['S_ramp_max_along_trajectory']
env = V['args']['env']
if VAR == 'n1':
    WSUP = arb(UPd(max(FM['far_w'], SR))); W1SUP = arb(UPd(max(FM['sI1'], SR))); W2SUP = arb(UPd(FM['sI2'])); WSUPc = WSUP; W1SUPc = W1SUP
elif VAR == 'lean4':
    WSUP = arb('7.476e-4'); W1SUP = arb('0.001161'); W2SUP = arb('0.4329') / 28; WSUPc = WSUP; W1SUPc = W1SUP
    ok('lean4 boxes >= n1 boxes', WSUP > max(FM['far_w'], SR) and W1SUP > max(FM['sI1'], SR) and (W2SUP - FM['sI2']).lower() > 0)
else:
    WSUP = arb('0.01'); W1SUP = arb('0.01'); W2SUP = arb(UPd(FM['sI2'])); WSUPc = arb('0.5'); W1SUPc = arb('0.02')
S0V = arb(math.nextafter(float(arb(env['S0V']).upper()), math.inf)); S1V = arb(env['S1V'])
W2SH = arb(math.nextafter(float((S1V / arb('54.75')).upper()), math.inf))
STIR = {0: {}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}, 4: {1: 1, 2: 7, 3: 6, 4: 1}}

# ------------------------------------------------------------------ certificate's symbolic chi_k (copied construction, k <= 4)
s = sp.Symbol('s', positive=True)
dlf = sp.Function('dl')(s); uf = sp.Function('u')(s); ef = sp.Function('e')(s); Ef = sp.Function('E')(s)
kf = dlf.diff(s); bf = uf.diff(s)
ETA = 2 * sp.sin(dlf / 2) ** 2 + bf * sp.sin(dlf) + uf * kf * sp.cos(dlf)
EPS = (ef / s + ETA) / (1 - ETA)
NUM = (1 - kf * uf + bf ** 2) * sp.sin(dlf) + kf * uf * bf * sp.cos(dlf); DEN = (1 - kf * uf) * sp.cos(dlf) - bf * sp.sin(dlf); PHI = NUM / DEN
NJ = 7
DS = sp.symbols('d0:%d' % NJ); US = sp.symbols('u0 b0 b1 b2 b3 b4 b5'); E0 = sp.Symbol('e0')


def to_syms(ex, K):
    for i in range(K, -1, -1): ex = ex.subs(Ef.diff(s, i) if i else Ef, EPS.diff(s, i) if i else EPS)
    for n in range(NJ, 0, -1): ex = ex.subs(ef.diff(s, n), -ETA.diff(s, n - 1))
    for n in range(NJ - 1, -1, -1): ex = ex.subs(uf.diff(s, n) if n else uf, US[n])
    for n in range(NJ - 1, -1, -1): ex = ex.subs(dlf.diff(s, n) if n else dlf, DS[n])
    return ex.subs(ef, E0)


Top = lambda F: (1 + Ef) * s * F.diff(s); Dop = lambda F: s * F.diff(s)
CHI = {}; Fb = bf; Fp = PHI; Db = bf
for kk in range(5):
    if kk: Fb, Fp, Db = Top(Fb), Top(Fp), Dop(Db)
    CHI[kk] = to_syms(sp.expand(Fb - Db), kk) + to_syms(Fp, kk)
b2, b3, b4 = US[3], US[4], US[5]
SYM = {}
for kk in range(5):
    c = CHI[kk]
    SYM[kk] = dict(A=c.subs({b2: 0, b3: 0, b4: 0}), B={2: sp.diff(c, b2).subs({b2: 0}), 3: sp.diff(c, b3), 4: sp.diff(c, b4)}, Q=sp.diff(c, b2, 2) / 2)
ETA_S = ETA.subs({bf: US[1], uf: US[0], kf: DS[1]}).subs(dlf, DS[0])
B22 = SYM[2]['B'][2]; BETA22 = B22 / s ** 2


def dsig(ex):
    return (sp.diff(ex, s) + sp.diff(ex, E0) * (-ETA_S) + sum(sp.diff(ex, DS[i]) * DS[i + 1] for i in range(5)) + sp.diff(ex, US[0]) * US[1]
            + sp.diff(ex, US[1]) * US[2] + sp.diff(ex, US[2]) * US[3])


DBETA22 = s * dsig(BETA22); assert b2 not in DBETA22.free_symbols
EPS_S = (E0 / s + ETA_S) / (1 - ETA_S)
print('symbolic done (%.0fs, %d MB)' % (time.time() - T0, rss()), flush=True)
IP = sp.Function('ipow')


def ipow(a, n):
    n = int(n)
    if n < 0: return 1 / ipow(a, -n)
    r = arb(1)
    for _ in range(n): r = r * a
    return r


fixpow = lambda ex: ex.replace(lambda q: q.is_Pow and q.exp.is_Integer, lambda q: IP(q.base, q.exp))
MODL = [{'sin': lambda a: a.sin(), 'cos': lambda a: a.cos(), 'ipow': ipow}]
ARGS = (s, E0, *DS[:6], US[0], US[1], US[2])
def _closure(e, pos):
    """sympy tree -> nested Python closures over arb (no compile(); used when a sub-expression is too large to compile under the cap)"""
    if e.is_Symbol:
        i = pos[e]; return lambda v: v[i]
    if e.is_Integer:
        c = arb(int(e)); return lambda v: c
    if e.is_Rational:
        c = arb(int(e.p)) / arb(int(e.q)); return lambda v: c
    if e.is_Add:
        fs = [_closure(a, pos) for a in e.args]

        def fadd(v):
            r = fs[0](v)
            for f_ in fs[1:]: r = r + f_(v)
            return r
        return fadd
    if e.is_Mul:
        fs = [_closure(a, pos) for a in e.args]

        def fmul(v):
            r = fs[0](v)
            for f_ in fs[1:]: r = r * f_(v)
            return r
        return fmul
    if isinstance(e, sp.sin):
        f_ = _closure(e.args[0], pos); return lambda v: f_(v).sin()
    if isinstance(e, sp.cos):
        f_ = _closure(e.args[0], pos); return lambda v: f_(v).cos()
    if e.func == IP:
        f_ = _closure(e.args[0], pos); n_ = int(e.args[1]); return lambda v: ipow(f_(v), n_)
    raise TypeError('unsupported node %s' % e.func)


def _compile(used, sub):
    try:
        return sp.lambdify(used, sub, modules=MODL)
    except (MemoryError, RecursionError):
        pos = {q: i for i, q in enumerate(used)}; f_ = _closure(sub, pos)
        return lambda *a: f_(a)


def _dag_program(ex, args):
    """unique-node topological program of a sympy DAG (shared sub-trees evaluated once); memory ~ #unique nodes"""
    index = {q: i for i, q in enumerate(args)}; prog = []
    stack = [(ex, False)]
    while stack:
        e, done = stack.pop()
        if e in index:
            continue
        if not done:
            stack.append((e, True))
            if not (e.is_Symbol or e.is_Rational):
                for a_ in e.args:
                    if a_ not in index and not (e.func == IP and a_ is e.args[1]):
                        stack.append((a_, False))
            continue
        if e.is_Symbol:
            raise KeyError(e)
        if e.is_Integer:
            op = ('c', arb(int(e)))
        elif e.is_Rational:
            op = ('c', arb(int(e.p)) / arb(int(e.q)))
        elif e.is_Add:
            op = ('+', [index[a_] for a_ in e.args])
        elif e.is_Mul:
            op = ('*', [index[a_] for a_ in e.args])
        elif isinstance(e, sp.sin):
            op = ('sin', index[e.args[0]])
        elif isinstance(e, sp.cos):
            op = ('cos', index[e.args[0]])
        elif e.func == IP:
            op = ('pow', index[e.args[0]], int(e.args[1]))
        else:
            raise TypeError('unsupported node %s' % e.func)
        index[e] = len(args) + len(prog); prog.append(op)
    out_i = index[ex]

    def f(*a):
        v = list(a)
        for op in prog:
            t = op[0]
            if t == 'c': v.append(op[1])
            elif t == '+':
                r = v[op[1][0]]
                for i in op[1][1:]: r = r + v[i]
                v.append(r)
            elif t == '*':
                r = v[op[1][0]]
                for i in op[1][1:]: r = r * v[i]
                v.append(r)
            elif t == 'sin': v.append(v[op[1]].sin())
            elif t == 'cos': v.append(v[op[1]].cos())
            else: v.append(ipow(v[op[1]], op[2]))
        return v[out_i]
    return f, len(prog)


EVAL_KIND = {}


def LAM(ex, name=''):
    """the certificate's own evaluator (sympy.lambdify, identical generated code => bit-identical enclosures) where its source compiles
    under the 800 MB cap; otherwise a DAG straight-line evaluator (same arb operations, different association order => enclosures
    can differ from the certificate's by ~1e-8 relative on these wide boxes)"""
    import gc
    exf = fixpow(sp.sympify(ex))
    try:
        f = sp.lambdify(ARGS, exf, modules=MODL); EVAL_KIND[name] = 'lambdify'
        return f
    except (MemoryError, RecursionError):
        gc.collect()
        f, n = _dag_program(exf, ARGS); EVAL_KIND[name] = 'dag(%d ops)' % n
        return f


FA = {kk: LAM(SYM[kk]['A'], 'A%d' % kk) for kk in range(5)}
BKEYS = [(2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4)]
FB = {(kk, i): LAM(SYM[kk]['B'][i], 'B%d%d' % (kk, i)) for (kk, i) in BKEYS}
FQ4 = LAM(SYM[4]['Q'], 'Q4'); FDB22 = LAM(DBETA22, 'DB22'); FETA = LAM(ETA_S, 'eta'); FEPS = LAM(EPS_S, 'eps')
print('evaluators:', EVAL_KIND, flush=True)
ev = lambda f, a: arb(UPf(arb(0) + f(*a)))
print('lambdified (%.0fs, %d MB)' % (time.time() - T0, rss()), flush=True)


def boxes(s0, s1, al, wsup, w1sup, w2sup, nj):
    S = s0.union(s1)
    kb, mb, pb, qs = HT.profile_bounds(s0); mu = LT.mu(s0)
    dlb = kb / mu
    X = S - STIP; Jp = C4.PSI.jets_any(X, float(X.mid()), nj); Jh = C4.H2.jets_any(X, float(X.mid()), nj)
    pj = lambda j: al * abs(Jp[j]) + al * al * abs(Jh[j])
    Ub = wsup + pj(0); B0b = w1sup + pj(1); B1b = w2sup + pj(2)
    sn = (dlb / 2).sin()
    eb = qs + 2 * s1 * sn * sn + (pb + Ub) * dlb
    k4b = (mb * (s1 + qs) + kb * (1 + kb * pb)) / 4
    bx = lambda v: arb(0, UPf(v))
    a = (S, bx(eb), bx(dlb), bx(kb), bx(mb), bx(pb / 4), bx(kb * (s1 + qs) / 4), bx(k4b), bx(Ub), bx(B0b), bx(B1b))
    return dict(S=S, a=a, e=arb(UPf(eb)), Jp=Jp, Jh=Jh, pj=pj)


def cell_n1(s0, s1, mode):
    """n1_chart.cell: ramp / core (k <= 3), alpha <= alpha_1"""
    wsup, w1sup = (WSUP, W1SUP) if mode == 'ramp' else (WSUPc, W1SUPc)
    bx = boxes(s0, s1, AL1, wsup, w1sup, W2SUP, 5); a = bx['a']; S = bx['S']
    A = [ev(FA[k], a) for k in range(4)]; B2 = [ev(FB[(k, 2)], a) if (k, 2) in FB else arb(0) for k in range(4)]
    B3 = [ev(FB[(k, 3)], a) if (k, 3) in FB else arb(0) for k in range(4)]
    eta = ev(FETA, a); eps = ev(FEPS, a); e = bx['e']
    dU = e * C13 * AL1 * P * (s1 + e) ** (P - 1)
    Pdd, Pddd = bx['pj'](3), bx['pj'](4)
    add = [arb(UPf(A[k] + B2[k] * Pdd + B3[k] * Pddd + (B2[k] / s0 ** 2 + 2 * B3[k] / s0 ** 3) * s1 * W2SUP + P ** k * dU)) for k in range(4)]
    beta = {'22': arb(UPf(B2[2] / s0 ** 2)), '32': arb(UPf(B2[3] / s0 ** 2 + 3 * B3[3] / s0 ** 3)), '33': arb(UPf(B3[3] / s0 ** 3)), 'D22': ev(FDB22, a)}
    Yp = 1 + arb(0, eta.upper()); Eb = arb(0, e.upper()); r = 1 / (1 + Eb / S)
    if mode == 'ramp':
        x = S + X0; q = (2 * x * Eb + Eb * Eb) / (1 + x * x); wr = (1 / (1 + q)) ** 2
        meas = max((Yp * r ** (2 * m) * wr for m in range(4)), key=lambda v: float(v.upper()))
    else:
        meas = max((Yp * r ** m for m in range(7)), key=lambda v: float(v.upper()))
    W = (1 + (S + X0) ** 2) ** -2
    return dict(s0=s0, s1=s1, add=add, beta=beta, eta=eta, eps=eps, e=e, meas=arb(UPf(meas)), W=arb(UPf(W)))


def cell_sh(s0, s1):
    """chart4_shell.cell: k <= 4, alpha <= 2.5e-4, member boxes"""
    bx = boxes(s0, s1, AL2, arb('0.5'), S0V, W2SH, 7); a = bx['a']; S = bx['S']; e = bx['e']
    A = [ev(FA[k], a) for k in range(5)]; Bv = {key: ev(f, a) for key, f in FB.items()}; Q4 = ev(FQ4, a)
    dU = e * C13 * AL2 * P * (s1 + e) ** (P - 1)
    Abar = [arb(UPf(A[k] + P ** k * dU)) for k in range(5)]
    eta = ev(FETA, a)
    Yp = 1 + arb(0, eta.upper()); Eb = arb(0, e.upper()); r = 1 / (1 + Eb / S)
    meas = max((Yp * r ** m for m in range(9)), key=lambda v: float(v.upper()))
    meas2 = max((r ** (-m) / (1 - arb(0, eta.upper())) for m in range(9)), key=lambda v: float(v.upper()))
    return dict(Abar=Abar, B=Bv, Q4=Q4, e=e, meas=meas, meas2=meas2, eps=ev(FEPS, a))


mx = lambda L: arb(UPf(max(L, key=lambda v: float(v.upper()))))
edges = [arb(14) - WS] + [arb(14) + arb(i) / 64 for i in range(14 * 64 + 1)] + [arb(28) + WS]
core_edges = [arb(28) + arb(i) / 4 for i in range(32 * 4 + 1)]
if VAR == 'members':                                        # sensitivity only: a few cells
    edges = edges[:3] + edges[-3:]; core_edges = core_edges[:3]
ramp = [cell_n1(edges[i], edges[i + 1], 'ramp') for i in range(len(edges) - 1) if not (VAR == 'members' and i == 2)]
print('ramp cells done: %d (%.0fs, %d MB)' % (len(ramp), time.time() - T0, rss()), flush=True)
core = [cell_n1(core_edges[i], core_edges[i + 1], 'core') for i in range(len(core_edges) - 1)]
print('core cells done: %d (%.0fs)' % (len(core), time.time() - T0), flush=True)
R = dict(sup_add=[UPf(mx([c['add'][k] for c in ramp])) for k in range(4)],
         beta22=UPf(mx([c['beta']['22'] for c in ramp])), beta32=UPf(mx([c['beta']['32'] for c in ramp])), beta33=UPf(mx([c['beta']['33'] for c in ramp])),
         Dbeta22=UPf(mx([c['beta']['D22'] for c in ramp])), eps=UPf(mx([c['eps'] for c in ramp])), e=UPf(mx([c['e'] for c in ramp])),
         rho_meas=UPf(mx([c['meas'] for c in ramp]) - 1))
if VAR != 'members':
    R['X_W'] = [UPf(sum((c['W'] * c['add'][k] ** 2 * (c['s1'] - c['s0']) for c in ramp), arb(0))) for k in range(4)]
C = dict(sup_add=[UPf(mx([c['add'][k] for c in core])) for k in range(4)], e=UPf(mx([c['e'] for c in core])))
# shell
SLO, SHI = arb('54.75'), arb('57.76'); NC = 49
sh_edges = [SLO + (SHI - SLO) * i / NC for i in range(NC + 1)]
shell = [cell_sh(sh_edges[i], sh_edges[i + 1]) for i in range(NC)]
print('shell cells done (%.0fs)' % (time.time() - T0), flush=True)
SH = dict(Abar=[UPf(mx([c['Abar'][k] for c in shell])) for k in range(5)], Bbar={'%d%d' % key: UPf(mx([c['B'][key] for c in shell])) for key in BKEYS},
          B422=UPf(mx([c['Q4'] for c in shell])), e=UPf(mx([c['e'] for c in shell])), eps_c=UPf(mx([c['eps'] for c in shell])),
          rho_meas=UPf(max(mx([c['meas'] for c in shell]), mx([c['meas2'] for c in shell])) - 1))

# ------------------------------------------------------------------ compare with the Lean literals / certified values
LL = G.lean_defs(L_CONSTS)
MAPR = dict(chiR0=('ramp', 'sup_add', 0), chiR1=('ramp', 'sup_add', 1), chiR2=('ramp', 'sup_add', 2), chiR3=('ramp', 'sup_add', 3),
            XR0=('ramp', 'X_W', 0), XR1=('ramp', 'X_W', 1), XR2=('ramp', 'X_W', 2), XR3=('ramp', 'X_W', 3),
            b22R=('ramp', 'beta22', None), b32R=('ramp', 'beta32', None), b33R=('ramp', 'beta33', None), db22R=('ramp', 'Dbeta22', None),
            epsR=('ramp', 'eps', None), eR=('ramp', 'e', None), rhoR=('ramp', 'rho_meas', None),
            chiC0=('core', 'sup_add', 0), chiC1=('core', 'sup_add', 1), eC=('core', 'e', None))
N1 = json.load(open(N1J)); C4R = json.load(open(C4J))['res']
cmp = {}
for nm, (blk, key, idx) in MAPR.items():
    src = R if blk == 'ramp' else C
    if key not in src:
        continue
    val = src[key][idx] if idx is not None else src[key]
    cert = (N1[blk][key][idx] if idx is not None else N1[blk][key])
    lit = LL[nm]
    cmp[nm] = dict(literal=G.fstr(lit, 16), replay=val, certified=cert, replay_eq_cert=bool(val == cert), room=float(lit / Fr(val) - 1), holds=bool(lit >= Fr(val)))
    print('%-7s lit %.16e replay %.16e cert %.16e  room %+.3e %s%s' % (nm, float(lit), val, cert, float(lit / Fr(val) - 1), 'ok' if lit >= Fr(val) else 'FAILS',
                                                                     '' if val == cert else '  (replay != cert)'), flush=True)
shcmp = {}
for k in range(5):
    shcmp['Abar%d' % k] = dict(replay=SH['Abar'][k], certified=C4R['Abar'][k]['up'], eq=SH['Abar'][k] == C4R['Abar'][k]['up'])
for kk in SH['Bbar']:
    shcmp['Bbar' + kk] = dict(replay=SH['Bbar'][kk], certified=C4R['Bbar'][kk]['up'], eq=SH['Bbar'][kk] == C4R['Bbar'][kk]['up'])
shcmp['B422'] = dict(replay=SH['B422'], certified=C4R['B422']['up'], eq=SH['B422'] == C4R['B422']['up'])
shcmp['e'] = dict(replay=SH['e'], certified=C4R['e']['up'], eq=SH['e'] == C4R['e']['up'])
shcmp['rho_meas'] = dict(replay=SH['rho_meas'], certified=C4R['rho_meas']['up'], eq=SH['rho_meas'] == C4R['rho_meas']['up'])
for k_, v in shcmp.items():
    print('shell %-9s replay %.10e cert %.10e %s' % (k_, v['replay'], v['certified'], 'equal' if v['eq'] else 'DIFFERENT'), flush=True)
# the 6-digit shell literals proposed for A5 (outward) and their room
shell_lits = {k_: dict(literal=G.dec(G.rup(Fr(v['replay']), 6)), room=float(G.rup(Fr(v['replay']), 6) / Fr(v['replay']) - 1)) for k_, v in shcmp.items()}
if VAR == 'n1':
    DEP = dict(chiR0=['A0'], chiR1=['A1'], chiR2=['A2', 'B22'], chiR3=['A3', 'B32', 'B33'], XR0=['A0'], XR1=['A1'], XR2=['A2', 'B22'], XR3=['A3', 'B32', 'B33'],
               b22R=['B22'], b32R=['B32', 'B33'], b33R=['B33'], db22R=['DB22'], epsR=['eps'], eR=[], rhoR=['eta'], chiC0=['A0'], chiC1=['A1'], eC=[])
    same = [nm for nm in cmp if all(EVAL_KIND.get(q) == 'lambdify' for q in DEP[nm])]
    other = [nm for nm in cmp if nm not in same]
    for nm in cmp: cmp[nm]['evaluator'] = 'certificate (lambdify)' if nm in same else 'DAG (independent order)'
    ok('n1 boxes, certificate evaluator: every Lean chart literal holds (%s)' % ','.join(same), all(cmp[nm]['holds'] for nm in same))
    ok('n1 boxes, certificate evaluator: replay within 1 ulp-level (rel <= 1e-15) of the pinned n1_chart value', all(abs(cmp[nm]['replay'] / cmp[nm]['certified'] - 1) <= 1e-15 for nm in same))
    NOTREP = {nm: cmp[nm]['room'] for nm in other if not cmp[nm]['holds']}
    print('NOT reproduced under the cap (DAG evaluator, independent association order):', NOTREP, flush=True)
ok('ramp shift e < 2^-19 (sliver cover by IVT, DESIGN1 A6)', R['e'] < float(WS.lower()))
out = dict(stage='GATES A0 replay_chart', variant=VAR, boxes=dict(w=float(WSUP.upper()), w1=float(W1SUP.upper()), w2=float(W2SUP.upper()),
           w_core=float(WSUPc.upper()), w1_core=float(W1SUPc.upper()), alpha_ramp_core='1.5e-4', shell=dict(alpha='2.5e-4', w='0.5', w1=float(S0V), w2=float(W2SH))),
           evaluators=EVAL_KIND, ramp=R, core=C, shell=SH, not_reproduced=(NOTREP if VAR == 'n1' else None), lean_literals=cmp, shell_compare=shcmp, shell_literals_6digit=shell_lits, checks=CHK,
           args=G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gcommon.py'), RT, N1J, C4J, L_CONSTS,
                              s1chart.__file__, HT.__file__, LT.__file__, C4.__file__, '/home/claude/s1spec/step3nl/psi3fun.py', '/home/claude/s1spec/step3nl/h2fun.py'],
                             extra=dict(variant=VAR)))
out['timing'] = dict(runtime_s=round(time.time() - T0, 1), maxrss_MB=rss())
import gc; gc.collect()
h = G.dump('replay_chart.json' if VAR == 'n1' else 'replay_chart_%s.json' % VAR, out)
print('replay sha', h, '(%.0fs, %d MB)' % (time.time() - T0, rss()))
