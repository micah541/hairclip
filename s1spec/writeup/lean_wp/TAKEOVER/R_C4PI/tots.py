"""[float; falsification attempt + fidelity, NOT a proof] Lean totS translated mechanically from the Lean text (EIS/Expr, EIS/DerivedSups, E02S/Defs, E02S/Expr, Cells/TotS)
with the literals of the working tree (new re-padded E02S/Const); (1) point values at the B&B's best points are compared with decide.json lb_point, (2) own random/local
search for a state with totS > U Lambda in each march cell."""
import re, math, json, random
H = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
rd = lambda f: open(H + f, encoding='utf-8').read().replace('\r\n', '\n')
def lits(f):
    return {m[1]: float(m[2]) for m in re.finditer(r'^\s+(\w+) := ([-0-9.eE+]+)\s*(?:--.*)?$', rd(f), re.M)}
class O(dict):
    __getattr__ = dict.__getitem__
CE = O(lits('EIS/Const.lean')); C2 = O(lits('E02S/Const.lean')); print(len(CE), len(C2))
Kr = math.exp((1 + 16.25 ** 2) ** (2 / 3) / 4)
src = re.sub(r'/-.*?-/', '', rd('EIS/Expr.lean') + rd('EIS/DerivedSups.lean').split('interp_statement')[0], flags=re.S)
src2 = re.sub(r'/-.*?-/', '', rd('E02S/Expr.lean'), flags=re.S)
def parse(s):
    out = {}
    for b in re.split(r'\n(?=def |end |structure |variable |namespace )', s):
        m = re.match(r'def (\w+)([^\n:]*(?:\([^)]*\)[^\n:]*)*): ℝ :=(.*)', b, re.S)
        if m: out[m[1]] = m[3].split('--')[0]
    return out
D1, D2 = parse(src), parse(src2)
print(sorted(D1), sorted(D2))
# mini parser for Lean arithmetic: tokens; function application by juxtaposition
TOK = re.compile(r'\s*(Real\.sqrt|![\[]|[A-Za-z_][\w.]*|\d+(?:\.\d+)?|⁻¹|[-+*/^(),\[\]:ℝ]|ℝ)')
class Ev:
    def __init__(s, C, al, N, P, R, defs): s.C, s.al, s.N, s.P, s.R, s.defs, s.memo = C, al, N, P, R, defs, {}
    def d(s, name, args=()):
        k = (name, tuple(map(tuple, args)) if args else ())
        if k not in s.memo: s.memo[k] = s.run(s.defs[name], args)
        return s.memo[k]
    def run(s, txt, args):
        t = []; i = 0; txt = txt.strip().replace('(31.25 : ℝ)', '31.25')
        while i < len(txt):
            if txt[i].isspace(): i += 1; continue
            m = TOK.match(txt, i); assert m, txt[i:i + 40]; t.append(m[1]); i = m.end()
        s0 = getattr(s, 'loc', None); s.loc = args; p = [0]
        def pk(): return t[p[0]] if p[0] < len(t) else None
        def nx(): p[0] += 1; return t[p[0] - 1]
        def expr():
            v = term()
            while pk() in ('+', '-'): v = v + term() if nx() == '+' else v - term()
            return v
        def term():
            v = powr()
            while pk() in ('*', '/'): v = v * powr() if nx() == '*' else v / powr()
            return v
        def powr():
            if pk() == '-': nx(); return -powr()
            v = app()
            while pk() in ('^', '⁻¹'):
                if nx() == '^': v = v ** app()
                else: v = 1 / v
            return v
        def isatom(x): return x is not None and (x == '(' or re.match(r'[A-Za-z_\d]', x))
        def atom():
            x = nx()
            if x == '(': v = expr(); assert nx() == ')', t; return v
            if re.match(r'\d', x): return float(x) if '.' in x else int(x)
            return name(x)
        def name(x):
            if x in ('Real.sqrt', 'max'):
                a = [atom() for _ in range(1 if x != 'max' else 2)]; return fsqrt(a[0]) if x != 'max' else fmax(a)
            if x == 'al': return s.al
            if x == 'KR16': return Kr
            if re.match(r's\d$', x): return s.loc[0][atom()]
            if x in ('C', 'CE', 'N', 'P', 'R'): return x
            if x == 'R.rs': return s.R['rs'][atom()][atom()]
            if '.' in x:
                a, b = x.split('.'); return dict(C=s.C, CE=CE, N=s.N, P=s.P, R=s.R)[a][b]
            # defined function: swallow C CE al N P R arguments and an optional (R.rs i)/sFar
            la = []
            while isatom(pk()):
                if pk() in ('C', 'CE', 'al', 'N', 'P', 'R'): nx(); continue
                if pk() == '(' and t[p[0] + 1] == 'R.rs': nx(); nx(); la = [s.R['rs'][int(nx())]]; assert nx() == ')'; continue
                if pk() == '(' and t[p[0] + 1] == 'sFar':
                    while nx() != ')': pass
                    la = [[s.P['S0s'], fmax([s.P['sI1r'], CE.S0V]), fmax([s.P['sI2r'], CE.S1V / 32])]]; continue
                break
            if x in s.defs: return s.d(x, la)
            return OTHER.d(x)
        def app(): return atom()
        v = expr(); assert p[0] == len(t), (t[p[0]:p[0] + 8], txt[:80]); s.loc = s0; return v
class X:
    def __init__(s, e): s.e = e
    def _b(a, b, o, r=False):
        b = b.e if isinstance(b, X) else repr(b); return let(f'({b}{o}{a.e})' if r else f'({a.e}{o}{b})')
    def __add__(s, o): return X._b(s, o, '+')
    def __radd__(s, o): return X._b(s, o, '+', 1)
    def __sub__(s, o): return X._b(s, o, '-')
    def __rsub__(s, o): return X._b(s, o, '-', 1)
    def __mul__(s, o): return X._b(s, o, '*')
    def __rmul__(s, o): return X._b(s, o, '*', 1)
    def __truediv__(s, o): return X._b(s, o, '/')
    def __rtruediv__(s, o): return X._b(s, o, '/', 1)
    def __pow__(s, o): return X._b(s, o, '**')
    def __neg__(s): return let(f'(-{s.e})')
LINES = []; SEEN = {}
def let(e):
    if e not in SEEN: SEEN[e] = f'v{len(SEEN)}'; LINES.append(f'{SEEN[e]}={e}')
    return X(SEEN[e])
def fsqrt(a): return let(f'sqrt({a.e})') if isinstance(a, X) else math.sqrt(a)
def fmax(a): return let('max(' + ','.join(z.e if isinstance(z, X) else repr(z) for z in a) + ')') if any(isinstance(z, X) for z in a) else max(a)
# opaque keys: Ev memo keys built from lists of X are by identity, harmless
def tot_sym(al, x, dbg=None):
    global OTHER
    A, B, D4, V0, V2, V4 = x; sq = fsqrt; c = CE
    N = O(A=A, B=B, D4=D4, V0=V0, V2=V2, V4=V4, W1=sq(A * (B + c.c1 * A)), W3=sq(B * (D4 + c.c1 * B)), V1=sq(V0 * (V2 + c.C1W * V0)), V3=sq(V2 * (V4 + c.C1W * V2)))
    ss = lambda K: [sq(N.A * (K * (c.PHX * N.A + 2 * N.W1))), sq(N.W1 * (K * (c.PHX * N.W1 + 2 * N.B))), sq(N.B * (K * (c.PHX * N.B + 2 * N.W3)))]
    rs = [ss(K) for K in (c.KREG01, c.KREG12, c.KREG24, c.KREG48, c.KREG812, Kr)]; k12 = ss(c.K12); s16 = rs[5]
    E1 = Ev(CE, al, N, None, None, D1); OTHER = E1
    P = O(sI1r=sq(V0 * (c.KW * (c.PSI1W * V0 + 2 * N.V1))), sI2r=sq(N.V1 * (c.KW * (c.PSI1W * N.V1 + 2 * V2))), supv2=sq(V2 * (c.KW * (c.PSI1W * V2 + 2 * N.V3))),
          S0r=fmax([k12[0], s16[0]]), S1r=fmax([k12[1], s16[1]]), S2r=fmax([k12[2], s16[2]]), sw16=s16[0], S0s=s16[0] + sq(S0PHI) * V0)
    P['Sall34'] = fmax([r[0] for r in rs] + [P.S0s]); E1.P = P
    R = O(rs=rs, w2tip=fmax([ss(C2.K2)[2], k12[2]])); E2 = Ev(C2, al, N, P, R, D2)
    ep, mu, ei = 1e-5, .08, 3e-5
    H_ = E2.d('R0p') + ep * E2.d('R2p') + mu * (E1.d('I0') + ei * E1.d('I2')); L_ = E2.d('forcE0') + ep * E2.d('forcE2') + mu * (E1.d('L0') + ei * E1.d('L2'))
    NG = E2.d('neg0') + ep * E2.d('neg2') + mu * (c.MU1 * V0 ** 2 + .5 * V2 ** 2 + ei * (.5 * V4 ** 2 + c.MU2 * V2 ** 2))
    return H_ + L_ - NG
S0PHI = min(CE.PHI34, CE.PHI34_c4)
r_ = tot_sym(X('al'), [X(z) for z in ('A', 'B', 'D4', 'V0', 'V2', 'V4')])
src_ = 'def tot(al, x):\n A,B,D4,V0,V2,V4=x\n ' + '\n '.join(LINES) + f'\n return {r_.e}\n'; ns = dict(sqrt=math.sqrt); exec(src_, ns); tot = ns['tot']; print('ops', len(LINES), flush=True)
flux0, flux2 = 1.64e-20, 8.0e-20; F0 = .08 * (flux0 + 3e-5 * flux2)
D = json.load(open('/home/claude/s1spec/step3nl_v4c_c4repad/out/decide.json'))['cells']; rnd = random.Random(5); import time
def rate(al, Lm, v, fl):
    a, b, v0, v2, d4, v4 = map(abs, v); n = math.sqrt(a * a + b * b + v0 * v0 + v2 * v2); s = math.sqrt(Lm)
    x = [s * a / n, s * b / n / math.sqrt(1e-5), s * d4 / math.sqrt(1e-5), s * v0 / n / math.sqrt(.08), s * v2 / n / math.sqrt(.08 * 3e-5), s * v4 / math.sqrt(.08 * 3e-5)]
    return (tot(al, x) + (F0 if fl else 0)) / Lm
import numpy as np
from scipy.optimize import minimize
for nm in [z for z in D if z.startswith('A1')]:
    r = D[nm]; a, lo, hi, U, fl = r['args']; best = -9; t = time.time()
    f = lambda u: -max(rate(a, z, [math.exp(min(20., max(-40., c))) for c in u], fl) for z in (lo, hi))
    for st in ([0, -1, -1, -1, -1, -1], [0, -3, -2, -6, -2, -6], [0, -4, -1, -5, -5, -6]):
        u = np.array(st, float)
        for _ in range(3): o = minimize(f, u, method='Nelder-Mead', options=dict(maxiter=1500, xatol=1e-7, fatol=1e-14, initial_simplex=np.vstack([u] + [u + (1.0 if _ < 2 else .1) * np.eye(6)[j] for j in range(6)]))); u = o.x
        best = max(best, -o.fun)
    print('[est]', nm, 'own max of (totS+F0)/L =', best, ' B&B point value', r['lb_point'], 'diff %.1e' % (best - r['lb_point']), ' U =', U, 'OK' if best <= U else 'VIOLATION', '%.0fs' % (time.time() - t), flush=True)
