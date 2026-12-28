"""Evaluator for the small part of Lean in which the base is defined: P2K/Base.lean (namespace SlabData) and P2K/Spline.lean.
The text of every definition used is taken from the Lean files, parsed, and evaluated; numbers are arb, TM (function of s in [-1,1] with its s-derivative), Python ints (natural numbers), exact rationals.
Grammar: fun, if-then-else, sums over Finset.range, + - * / ^, sqrt, exp, application by juxtaposition, D.field / D.def, definition by cases 0, 1, .., n + 1, _.
Conventions checked by assertion: binders of the definitions, the `variable` line of section "The spline".  Subtraction of two naturals is truncated, as in Lean."""
import re, hashlib, sys
sys.setrecursionlimit(10000)
from flint import arb, fmpq, arb_poly, arb_series, ctx
ND = 20
def tr_(p):
    """polynomial of degree <= ND; dropped terms go, by absolute value, into the constant term"""
    c = p.coeffs()
    if len(c) <= ND + 1: return p
    r = arb(0)
    for v in c[ND + 1:]: r += abs(v).upper()
    if not r.is_finite(): raise ArithmeticError('not finite')
    c = c[:ND + 1]; c[0] = c[0] + arb(0, r.upper()); return arb_poly(c)
def sab(p):
    r = arb(0)
    for v in p.coeffs(): r += abs(v).upper()
    r = r.upper()
    if not r.is_finite(): raise ArithmeticError('not finite')
    return r
def mid_(p): return arb_series([v.mid() for v in p.coeffs()], ND + 1)
def root(p, op):
    """1/p, sqrt p, p^(1/3): y0 = power series of the midpoints; |residual| <= e < 1/2 gives the relative error <= 2 e"""
    old = ctx.cap; ctx.cap = ND + 1
    try:
        m = mid_(p); y = (1 / m if op == 'inv' else m.sqrt() if op == 'sqrt' else (m.log() / 3).exp()); y = arb_poly([v.mid() for v in y.coeffs()])
    finally: ctx.cap = old
    if not (p.coeffs()[0] - sab(p - p.coeffs()[0]) > 0): raise ArithmeticError('sign of the argument')
    if op == 'inv': e = sab(p * y - 1)
    else: e = sab((y * y if op == 'sqrt' else y * y * y) * root(p, 'inv') - 1)
    assert e < fmpq(1, 2), e
    return tr_(y * arb_poly([1 + arb(0, (2 * e).upper())]))           # (1+r)^(1/2), (1+r)^(1/3), 1/(1+r): 1 + d with |d| <= 2|r| for |r| < 1/2; sign of y0: positive root
class TM:
    """v: Taylor model of a function of s on [-1,1]; d: Taylor model of its derivative"""
    __slots__ = ('v', 'd')
    def __init__(s, v, d): s.v, s.d = v, d
    @staticmethod
    def of(z): return z if isinstance(z, TM) else TM(arb_poly([arb(z) if isinstance(z, (int, fmpq)) else z]), arb_poly([0]))
    def __add__(a, b): b = TM.of(b); return TM(a.v + b.v, a.d + b.d)
    __radd__ = __add__
    def __neg__(a): return TM(-a.v, -a.d)
    def __sub__(a, b): b = TM.of(b); return TM(a.v - b.v, a.d - b.d)
    def __rsub__(a, b): return -(a - b)
    def __mul__(a, b):
        if isinstance(b, TM): return TM(tr_(a.v * b.v), tr_(a.d * b.v + a.v * b.d))
        b = arb(b); return TM(a.v * b, a.d * b)
    __rmul__ = __mul__
    def inv(a): y = root(a.v, 'inv'); return TM(y, tr_(-a.d * tr_(y * y)))
    def __truediv__(a, b): return a * b.inv() if isinstance(b, TM) else a * (1 / arb(b))
    def __rtruediv__(a, b): return a.inv() * b
    def sqrt(a): y = root(a.v, 'sqrt'); return TM(y, tr_(a.d * tr_(y * root(a.v, 'inv'))) * fmpq(1, 2))
    def cbrt(a): y = root(a.v, 'cbrt'); return TM(y, tr_(a.d * tr_(y * root(a.v, 'inv'))) * fmpq(1, 3))
    def exp(a): return Exp(a)
    def range(a): c = a.v.coeffs() or [arb(0)]; return c[0] + arb(0, sab(arb_poly([0] + c[1:])))
class Exp:
    """exp of a TM, kept as its logarithm"""
    def __init__(s, a): s.log_ = a
LD = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2K/'
TOK = re.compile(r'\s*(?:(\d+)|([A-Za-zκθℓλτℝ_][\w₀-₉\'κθℓλτ]*(?:\.[A-Za-z_][\w\']*)*)|(\.[a-z]\w*)|(=>|:=|[∑∫∈√()+\-*/^,=≤<∨∧↦|:]))')
def tokens(s):
    r = []; i = 0; s = s.rstrip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise SyntaxError('token at: ' + s[i:i + 40])
        i = m.end(); r.append(('n', int(m[1])) if m[1] else ('i', m[2]) if m[2] else ('f', m[3]) if m[3] else ('o', m[4]))
    return r + [('e', None)]
class P:
    def __init__(s, t): s.t = t; s.i = 0
    def pk(s): return s.t[s.i]
    def nx(s): s.i += 1; return s.t[s.i - 1]
    def op(s, v):
        if s.t[s.i] == ('o', v) or s.t[s.i] == ('i', v): s.i += 1; return True
        return False
    def need(s, v):
        if not s.op(v): raise SyntaxError(f'expected {v}, got {s.t[s.i:s.i + 6]}')
    def expr(s):
        if s.op('fun'):
            v = []
            while not (s.op('=>') or s.op('↦')): v.append(s.nx()[1])
            b = s.expr()
            for x in reversed(v): b = ('fun', x, b)
            return b
        if s.op('if'): c = s.prop(); s.need('then'); a = s.expr(); s.need('else'); return ('if', c, a, s.expr())
        if s.op('∑'): v = s.nx()[1]; s.need('∈'); assert s.nx()[1] == 'Finset.range'; n = s.atom(); s.need(','); return ('sum', v, n, s.expr())
        return s.add()
    def prop(s):
        a = s.conj()
        while s.op('∨'): a = ('or', a, s.conj())
        return a
    def conj(s):
        a = s.rel()
        while s.op('∧'): a = ('and', a, s.rel())
        return a
    def rel(s):
        if s.pk() == ('o', '('):                                   # parenthesis around a proposition
            j = s.i; s.i += 1
            try:
                a = s.prop()
                if a[0] in ('or', 'and', 'cmp') and s.op(')'): return a
            except SyntaxError: pass
            s.i = j
        a = s.add(); o = s.nx()[1]; assert o in ('=', '≤', '<'), o; return ('cmp', o, a, s.add())
    def add(s):
        a = ('neg', s.mul()) if s.op('-') else s.mul()
        while True:
            if s.op('+'): a = ('bin', '+', a, s.mul())
            elif s.op('-'): a = ('bin', '-', a, s.mul())
            else: return a
    def mul(s):
        a = s.pow()
        while True:
            if s.op('*'): a = ('bin', '*', a, s.pow_or_binder())
            elif s.op('/'): a = ('bin', '/', a, s.pow())
            else: return a
    def pow_or_binder(s): return s.expr() if s.pk() == ('o', '∑') else s.pow()
    def pow(s):
        a = s.app()
        if s.op('^'): return ('bin', '^', a, s.pow())
        return a
    def app(s):
        if s.op('√'): return ('app', ('id', 'sqrt'), s.atom())
        a = s.atom()
        while s.pk()[0] in 'ni' and s.pk()[1] not in ('then', 'else', 'fun', 'if') or s.pk() == ('o', '('): a = ('app', a, s.atom())
        return a
    def atom(s):
        k, v = s.nx()
        if k == 'n': a = ('num', v)
        elif k == 'i': a = ('id', v)
        elif (k, v) == ('o', '('):
            a = s.expr()
            if s.op(':'):
                t = s.nx()[1]; assert t == 'ℝ', t; a = ('real', a)
            s.need(')')
        else: raise SyntaxError(f'atom {k, v}: {s.t[s.i - 4:s.i + 4]}')
        while s.pk()[0] == 'f': a = ('meth', s.nx()[1][1:], a, s.atom() if s.t[s.i - 1][1] == '.choose' else None)
        return a
def parse(txt):
    p = P(tokens(txt)); e = p.expr(); assert p.pk()[0] == 'e', ('rest', p.t[p.i:p.i + 8]); return e
def real(v): return arb(v) if isinstance(v, (int, fmpq)) else v
def bn(o, a, b):
    if o == '^':
        if isinstance(b, int): return a ** b if not isinstance(a, TM) else spow(a, b)
        assert b == fmpq(1, 3); return a.cbrt()                       # the only real power in the text (argument proved positive)
    I = isinstance(a, int) and isinstance(b, int)
    if o == '/': return fmpq(a, b) if I else real(a) / real(b)
    if o == '-' and I: return max(a - b, 0)                          # naturals
    if isinstance(a, fmpq): a = arb(a)
    if isinstance(b, fmpq): b = arb(b)
    return a + b if o == '+' else a - b if o == '-' else a * b
def spow(a, n):
    r = None
    for _ in range(n): r = a if r is None else r * a
    return TM.of(1) if r is None else r
def names(e, bd=frozenset()):
    """free names of an expression"""
    if not isinstance(e, tuple): return set()
    if e[0] == 'id': return {e[1].split('.')[0]} - bd
    if e[0] == 'fun': return names(e[2], bd | {e[1]})
    if e[0] == 'sum': return names(e[2], bd) | names(e[3], bd | {e[1]})
    r = set()
    for x in e[1:]: r |= names(x, bd)
    return r
def kid(x): return x if isinstance(x, int) else ('o', id(x))
class Env:
    """definitions: name -> (parameters, body) or (parameters, cases)"""
    def __init__(s, D): s.D = D; s.defs = {}; s.pre = {}; s.memo = {}; s.fv = {}; s.sha = {}
    def fresh(s): s.memo.clear()
    def add(s, name, params, body, memo=False): s.defs[name] = (params, body, memo)
    def ev(s, e, v):
        k = e[0]
        if k == 'num': return e[1]
        if k == 'id': return s.name(e[1], v)
        if k == 'bin': return bn(e[1], s.ev(e[2], v), s.ev(e[3], v))
        if k == 'neg': return -s.ev(e[1], v)
        if k == 'real': return s.ev(e[1], v)
        if k == 'app': return s.ev(e[1], v)(s.ev(e[2], v))
        if k == 'fun':
            if id(e) not in s.fv: s.fv[id(e)] = sorted(names(e))
            fk = ('fun', id(e)) + tuple(kid(v[z]) for z in s.fv[id(e)] if z in v)
            if fk in s.memo: return s.memo[fk][0]
            def f(x, e=e, v=v): return s.ev(e[2], {**v, e[1]: x})
            m = {}
            def g(x):
                if not isinstance(x, int): return f(x)
                if x not in m: m[x] = f(x)
                return m[x]
            s.memo[fk] = (g, v); return g
        if k == 'if': return s.ev(e[2] if s.pr(e[1], v) else e[3], v)
        if k == 'sum':
            r = 0
            for n in range(s.ev(e[2], v)): r = bn('+', r, s.ev(e[3], {**v, e[1]: n}))
            return r
        if k == 'meth':
            import math; a = s.ev(e[2], v)
            return math.factorial(a) if e[1] == 'factorial' else math.comb(a, s.ev(e[3], v)) if e[1] == 'choose' else (lambda n: math.perm(a, n)) if e[1] == 'descFactorial' else 1 / 0
        raise ValueError(k)
    def pr(s, e, v):
        if e[0] == 'or': return s.pr(e[1], v) or s.pr(e[2], v)
        if e[0] == 'and': return s.pr(e[1], v) and s.pr(e[2], v)
        a, b = s.ev(e[2], v), s.ev(e[3], v); o = e[1]
        if isinstance(a, int) and isinstance(b, int): return a == b if o == '=' else a <= b if o == '≤' else a < b
        assert o in '<≤', o; z = TM.of(real(a)) - real(b); z = z.range()             # reals: decided for all s by the sign of the difference
        if z < 0: return True
        if z > 0: return False
        raise ArithmeticError('undecided comparison')
    def name(s, n, v):
        import math
        if n in v: return v[n]
        if '.' in n:
            h, r = n.split('.', 1)
            if h in v and isinstance(v[h], int) and r == 'descFactorial': return lambda j: math.perm(v[h], j)
            assert h == 'D', n
            if hasattr(s.D, r): return getattr(s.D, r)
            return s.fn('SlabData.' + r, v)
        if n == 'exp': return lambda x: real(x).exp()
        if n == 'sqrt': return lambda x: real(x).sqrt()
        return s.fn(n if n in s.defs else 'SlabData.' + n, v)
    def fn(s, n, v):
        pa, body, memo = s.defs[n]
        def cur(got):
            if len(got) == len(pa): return run(got)
            key = ('part', n) + tuple(map(kid, got))
            if key not in s.memo: s.memo[key] = ((lambda x: cur(got + [x])), got)
            return s.memo[key][0]
        def run(got):
            key = (n,) + tuple(map(kid, got)) if memo else None
            if memo and key in s.memo: return s.memo[key][0]
            loc = dict(zip(pa, got))
            if isinstance(body, list):
                x = got[-1]
                for pat, b in body:
                    if pat == '_': r = s.ev(b, loc); break
                    if isinstance(pat, int):
                        if x == pat: r = s.ev(b, loc); break
                    elif x >= 1: r = s.ev(b, {**loc, pat: x - 1}); break
            else: r = s.ev(body, loc)
            if memo: s.memo[key] = (r, got)                          # got is kept alive: ids stay unique
            return r
        return cur([])
def rd(f, sh): b = open(LD + f, 'rb').read(); sh[f] = hashlib.sha256(b).hexdigest(); return b.decode()
SPL = ['x', 'v', 'p', 'q']
VARLINE = 'variable (x : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (p q : ℕ → ℝ)'
def load(D):
    E = Env(D); B = rd('Base.lean', E.sha); S = rd('Spline.lean', E.sha); assert VARLINE in S and 'variable (D : SlabData)\n' in B
    def body(t, nm):
        m = re.search(r'^def %s\b(.*?)(?=^/--|^def |^theorem |^variable|^section|^end|^structure)' % re.escape(nm), t, re.S | re.M); assert m, nm; return re.sub(r'--.*', '', m[1]).strip()
    def split(h):
        """binders, result type"""
        ps = []; i = 0
        while True:
            m = re.match(r'\s*\(([^:()]+):[^()]*(?:\([^()]*\))?[^()]*\)', h[i:])
            if not m: return ps, h[i:].strip()
            ps += m[1].split(); i += m.end()
    def cases(t):
        r = []
        for m in re.finditer(r'\| (.*?) => (.*?)(?=\n  \| |\Z)', t, re.S):
            pat = m[1].strip(); r.append((int(pat) if pat.isdigit() else '_' if pat == '_' else pat.split(' + 1')[0], parse(m[2])))
        return r
    def one(t, nm, pre, tag, memo=False, extra=(), lean=None):
        b = body(t, nm)
        if pre and '\n  |' in b: b = re.sub(r'(?<![\w.])%s(?![\w.])' % nm, nm + ' ' + ' '.join(pre), b)     # self-reference: Lean fixes the section variables
        if ':=' in b: h, e = b.split(':=', 1); ps, ty = split(h); E.add(tag + nm, list(pre) + ps, parse(e), memo)
        else: h, c = re.split(r'\n', b, maxsplit=1) if '\n  |' in b else (b, ''); ps, ty = split(h.rsplit(':', 1)[0]); E.add(tag + nm, list(pre) + ps + ['·'], cases('\n' + c if c.startswith('  |') else c), memo)
        E.pre[nm] = b
    for n in ('pol', 'l', 'lam', 'last', 'x', 'h', 'H', 'v', 'k', 'th', 'c', 'the'): one(B, n, [], 'SlabData.', memo=n in ('l', 'x', 'h', 'H', 'v'))
    for n in ('glue', 'glueL', 'rf', 'ej', 'ec', 'HL'): one(S, n, [], '', memo=n == 'ec')
    for n in ('el', 'sp', 'spL', 'kB'): one(S, n, SPL, '')
    t = body(S, 'thB'); assert '∫ t in (0 : ℝ)..y, kB x v p q n 0 t' in t and '| j + 1 => kB x v p q n j' in t   # integral: handled by the caller
    return E
if __name__ == '__main__':
    import types
    E = load(types.SimpleNamespace())
    for n, (p, b, m) in E.defs.items(): print(n, p, b if not isinstance(b, list) else [q[0] for q in b])
