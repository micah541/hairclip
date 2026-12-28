"""R_P1FIN: own evaluation of P1F.DataF.OK / P1F.SignsF, written from the Lean text L/P1F/*.lean.  Not used: fields.py, rate_f.py, fcore.py, own_lib.py."""
import os, sys, re, json, zlib, pickle, hashlib, math, time, resource
from fractions import Fraction as Q
from flint import arb, acb, arb_mat, arb_poly, ctx, fmpq
ROOT = '/mnt/c/Users/micahw/hairclip/'; T = ROOT + 's1spec/writeup/lean_wp/TAKEOVER/'; RUN = T + 'P1X/run1/'; LN = ROOT + 'lean/CWFlow/Hairclip/'
def H(b): return hashlib.sha256(b).hexdigest()
class Bad(Exception): pass
def ok(x):
    if not x.is_finite(): raise Bad('nan/inf')
    return x
def R(q):                                            # exact rational or double -> ball
    if isinstance(q, Q): return arb(fmpq(q.numerator, q.denominator))
    if isinstance(q, float):
        if not math.isfinite(q): raise Bad('float')
    return arb(q)
def LE(a, b): a, b = ok(R(a) if not isinstance(a, arb) else a), ok(R(b) if not isinstance(b, arb) else b); return a.upper() <= b.lower()
def LT(a, b): a, b = ok(R(a) if not isinstance(a, arb) else a), ok(R(b) if not isinstance(b, arb) else b); return a.upper() < b.lower()
def S2(x): return ok(ok(x) * x)
def SUM(it):
    s = arb(0)
    for x in it: s += x
    return ok(s)
def up(x): return ok(arb(ok(x).abs_upper()))
def dy(p): m, e = int(p[0]), int(p[1]); return Q(m) * Q(2) ** e
def rat(s):
    s = s.strip().replace(' ', '')
    if '/' in s: a, b = s.split('/'); return Q(int(a), int(b))
    return Q(s)
def lean_file(rel):
    t = open(LN + rel, encoding='utf8').read(); t = re.sub(r'/-.*?-/', ' ', t, flags=re.S); return re.sub(r'--.*', ' ', t)
def lean_modes(t, name):
    """token scan, no regex on whole tuples: split file at 'def'"""
    defs = {}
    for blk in re.split(r'\b(?:private\s+)?def\s+', t)[1:]:
        nm = blk.split(None, 1)[0]; body = blk.split(':=', 1)[1]; body = body.split('\nend ')[0]; defs[nm] = body.strip()
    top = defs[name]; assert top.startswith('[') and top.endswith('].flatten'); parts = [x.strip() for x in top[1:-len('].flatten')].split(',')]
    assert len(set(parts)) == len(parts) and set(parts) == {x for x in defs if x.startswith(name + '_')}
    out = []
    for p in parts:
        b = defs[p]; b = re.sub(r'\bprivate\b\s*$', '', b).strip(); assert b[0] == '[' and b[-1] == ']', b[-30:]
        v = json.loads(b.replace('(', '[').replace(')', ']')); assert all(len(x) == 3 for x in v); out += [tuple(x) for x in v]
    return out
def lean_q(t, name): return rat(re.search(rf'def {name} : ℚ := ([^\n]*)', t)[1])
class Lean: pass
def lean():
    L = Lean(); a = lean_file('C1/Gamma0Data.lean'); b = lean_file('Cert4Split/End96Data.lean'); c = lean_file('Cert4Split/Statements.lean')
    L.g = lean_modes(a, 'gamma0Modes'); L.m = lean_modes(b, 'modes96'); L.lo, L.hi, L.L0 = (lean_q(a, n) for n in ('b2_lo_q', 'b2_hi_q', 'L0_q')); L.s96, L.Llo, L.Lhi = (lean_q(b, n) for n in ('sigma96_q', 'L96_lo_q', 'L96_hi_q'))
    L.e = [rat(x) for x in re.search(r'def e96 : Fin 5 → ℚ := !\[(.*?)\]', c)[1].split(',')]; assert len(L.e) == 5 and len(L.g) == 3761 and len(L.m) == 2800; return L
def lc(l, M):
    v = [Q(0)] * (M + 1)
    for n, m, e in l: assert 1 <= n <= M; v[n] += Q(m) * Q(2) ** e
    return v
def rec(k): b = open(RUN + f's_{k:05d}.json', 'rb').read(); return json.loads(b), H(b)
def cen(k, j):
    z = open(RUN + f's_{k:05d}.pkl.z', 'rb').read(); assert H(z) == j['sha256']; pr, C = pickle.loads(zlib.decompress(z)); assert type(pr) is int and len(C) == j['K'] + 1
    for r in C: assert len(r) == j['M'] and all(type(x) is int for x in r)
    return pr, C
def ini(): j = json.load(open(RUN + 'init.json')); return dy(j['beta_dyadic']), Q(int(j['e_rational'][0]), int(j['e_rational'][1]))
NS = 69; assert not os.path.exists(RUN + f's_{NS:05d}.json') and os.path.exists(RUN + f's_{NS-1:05d}.json')
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
