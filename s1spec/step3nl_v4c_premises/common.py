"""Shared helpers of the premise-certificate stage (step3nl_v4c_premises).  Exact comparison: arb end points are converted to Fractions
(man_exp) and compared with the Lean decimals as Fractions.  Lean statements are embedded as text and asserted to occur in the Lean source."""
import sys, os, json, hashlib, re, platform, math
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from flint import arb, ctx
import flint
ctx.prec = 128
HERE = '/home/claude/s1spec/step3nl_v4c_premises'
S1S = '/home/claude/s1spec'
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
MANS = [f'{S1S}/step4/p2/out_v40/FINAL_manifest_v40.json', f'{S1S}/step4/p2/out/FINAL_manifest.json']
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()

def q_of(a):
    """exact Fraction of an exact arb (radius 0)"""
    assert a.is_exact() and a.is_finite()
    m, e = a.man_exp(); return Fr(int(m)) * Fr(2) ** int(e)
def hi(a): return q_of(a.upper())
def lo(a): return q_of(a.lower())
def up(q):
    """double >= q"""
    f = float(q)
    while Fr(f) < q: f = math.nextafter(f, math.inf)
    return f
def dn(q):
    f = float(q)
    while Fr(f) > q: f = math.nextafter(f, -math.inf)
    return f
def A(q):
    q = Fr(q); return arb(q.numerator) / arb(q.denominator)

def _strip(s):
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S); s = re.sub(r'--[^\n]*', ' ', s); return ' '.join(s.split())
_cache = {}
LEANF = set()
def lean_has(f, *texts):
    """the Lean source f (comments removed, white space normalised) contains each text"""
    p = f'{LEAN}/{f}'; LEANF.add(p)
    if p not in _cache: _cache[p] = _strip(open(p, encoding='utf-8').read())
    for t in texts:
        assert ' '.join(t.split()) in _cache[p], ('Lean statement changed', f, t)

class Rec:
    def __init__(s): s.rows = {}; s.ok = True
    def up(s, name, val, lit, dom):   # val: arb or Fraction, certified upper bound of the Lean quantity; statement  quantity <= lit
        v = hi(val) if isinstance(val, arb) else Fr(val); L = Fr(lit); ok = v <= L; s.ok &= ok
        s.rows[name] = dict(kind='certified', dir='up', raw=up(v), lit=str(lit), ok=ok, room_abs=dn(L - v), room_rel=(float((L - v) / abs(L)) if L else None), domain=dom)
        assert (Fr(up(v)) <= L) or not ok, ('double rounding passes the literal', name)
    def down(s, name, val, lit, dom):  # certified lower bound; statement  lit <= quantity
        v = lo(val) if isinstance(val, arb) else Fr(val); L = Fr(lit); ok = v >= L; s.ok &= ok
        s.rows[name] = dict(kind='certified', dir='down', raw=dn(v), lit=str(lit), ok=ok, room_abs=dn(v - L), room_rel=(float((v - L) / abs(L)) if L else None), domain=dom)
    def show(s):
        for k, r in s.rows.items(): print(('OK  ' if r['ok'] else 'FAIL'), k, r['dir'], repr(r['raw']), 'lit', r['lit'], 'room_abs %.3g' % r['room_abs'], 'rel', r['room_rel'])

def pins():
    P = {}
    def walk(o, tag):
        if isinstance(o, dict):
            if isinstance(o.get('path'), str) and isinstance(o.get('sha256'), str):
                p = o['path']; p = p if p.startswith('/') else f'{S1S}/step4/{p}'; P.setdefault(os.path.normpath(p), []).append((tag, o['sha256']))
            for v in o.values(): walk(v, tag)
        elif isinstance(o, list):
            for v in o: walk(v, tag)
    for m in MANS: walk(json.load(open(m)), os.path.basename(m))
    return P

def finish(name, rec, inputs, extra, t_note=None):
    """writes $PREM_OUT/name.json with the args block"""
    out = os.environ.get('PREM_OUT', f'{HERE}/out'); assert os.path.abspath(out).startswith(HERE + '/'); os.makedirs(out, exist_ok=True)
    fs = set(inputs) | LEANF | set(MANS)
    for m in list(sys.modules.values()):
        f = getattr(m, '__file__', None)
        if f and f.startswith('/home/claude/') and not f.startswith(HERE): fs.add(os.path.abspath(f))
    P = pins(); ib = {}
    for p in sorted(fs):
        s = sha(p); pp = P.get(p, []); bad = [x for x in pp if x[1] != s and not x[0] == 'FINAL_manifest.json']   # closed v3.2 manifest: older versions of a path may differ
        assert not bad, ('PIN MISMATCH', p, bad); ib[p] = dict(sha256=s, pinned_by=sorted({x[0] for x in pp if x[1] == s}))
    own = {p: sha(p) for p in (os.path.abspath(sys.argv[0]), f'{HERE}/common.py')}
    d = dict(label='[cert]', ok=rec.ok, fields=rec.rows, **extra,
             args=dict(argv=[os.path.basename(sys.argv[0])] + sys.argv[1:], prec=ctx.prec, python=platform.python_version(), flint=flint.__version__, inputs=ib,
                       unpinned=[p for p, v in ib.items() if not v['pinned_by'] and p not in MANS], scripts=own))
    json.dump(d, open(f'{out}/{name}', 'w'), indent=1, sort_keys=True)
    rec.show(); print(name, 'ALL OK' if rec.ok else 'SOME FAIL', sha(f'{out}/{name}')[:16])
