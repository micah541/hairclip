"""Tables that are written, read back, and checked as read.
Every program with a table has two modes:   make TABLE   computes the numbers and writes them;   check TABLE RESULT [...]   takes every printed number from the file (exact rational parsing, `Fr`) and evaluates all clauses
with these numbers; RESULT holds the verdict and the sha256 of the table that was read.  `all: true` occurs only in RESULT.
Number formats: decimal strings, 'n/2^k' (dyadic), the symbols 'xChi1', '19/10*l'."""
import json, hashlib, sys
from fractions import Fraction as Fr
from flint import arb, arb_mat
def fr(s):
    if '/2^' in s: n, k = s.split('/2^'); return Fr(int(n), 2 ** int(k))
    return Fr(s)
def A(q): q = Fr(q); return arb(q.numerator) / q.denominator
def dys(v, k):
    """dyadic string with 2^-k nearest to the midpoint of v"""
    n, e = arb(v.mid()).man_exp(); n, e = int(n), int(e); q = Fr(n) * Fr(2) ** e; return '%d/2^%d' % ((q * 2 ** k + Fr(1, 2)).__floor__(), k)
def exs(v):
    """an exact arb as a dyadic string"""
    assert v.is_exact(); n, e = v.man_exp(); n, e = int(n), int(e); return '%d/2^%d' % (n, -e) if e < 0 else '%d/2^0' % (n * 2 ** e)
class Tab:
    def __init__(s, mode, path): s.mode, s.path = mode, path; s.d = {} if mode == 'make' else json.load(open(path)); s.used = set()
    def s(s, k, f):
        """the printed string of key k (made by f() in mode make)"""
        s.used.add(k)
        if s.mode == 'make': assert k not in s.d, k; s.d[k] = f()
        return s.d[k]
    def q(s, k, f): return fr(s.s(k, f))
    def a(s, k, f): return A(s.q(k, f))
    def done(s):
        assert set(s.d) == s.used, ('unused keys', list(set(s.d) - s.used)[:5])
        if s.mode == 'make': json.dump(s.d, open(s.path, 'w'), indent=0)
    def sha(s): return hashlib.sha256(open(s.path, 'rb').read()).hexdigest()
class Chk:
    def __init__(s): s.bad, s.room, s.n = {}, {}, {}
    def le(s, n, a, b, strict=False, at=None):
        a, b = [v if isinstance(v, arb) else A(v) for v in (a, b)]; s.n[n] = s.n.get(n, 0) + 1
        if not ((a < b) if strict else (a <= b)): s.bad.setdefault(n, []).append(at)
        if bool(b > 0) and bool(a > 0): s.room[n] = min(s.room.get(n, 9e99), float((b / a).lower()))
    def ok(s, n, v, at=None):
        s.n[n] = s.n.get(n, 0) + 1
        if not v: s.bad.setdefault(n, []).append(at)
    def result(s, path, tab, **kw):
        o = dict(all=not s.bad, bad={k: [len(v), v[:80]] for k, v in s.bad.items()}, table=tab.path.split('/')[-1], table_sha256=tab.sha(), comparisons=s.n, room={k: '%.9g' % v for k, v in s.room.items()}, **kw)
        json.dump(o, open(path, 'w'), indent=0, default=str); print(json.dumps(dict(all=o['all'], bad=o['bad'])))
        return o
