"""GATES common helpers: sha256, manifest_v39 pin lookup, args block, outward decimal rounding, deterministic JSON dump.
Run every script as:  PYTHONHASHSEED=0 nice -n 19 python3 -B <script>   (no writes outside GATES/out)."""
import os, sys, json, hashlib, platform, math
from fractions import Fraction
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from flint import arb

getcontext().prec = 80
GATES = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GATES'
OUT = os.environ.get('GATES_OUT', os.path.join(GATES, 'out'))
MANIFEST = '/home/claude/s1spec/step4/p2/out_v39/FINAL_manifest_v39.json'
STEP4 = '/home/claude/s1spec/step4'
REPO = '/mnt/c/Users/micahw/hairclip'
LEAN = os.path.join(REPO, 'lean/CWFlow/Hairclip')


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 16), b''):
            h.update(blk)
    return h.hexdigest()


def _manifest_pins():
    m = json.load(open(MANIFEST))
    pins = {}

    def add(path, h):
        if not isinstance(path, str) or not isinstance(h, str):
            return
        ap = path if path.startswith('/') else os.path.normpath(os.path.join(STEP4, path))
        pins.setdefault(ap, set()).add(h)
    for st in m['stages']:
        for key in ('inputs', 'outputs'):
            for e in st.get(key, []) or []:
                if isinstance(e, dict):
                    add(e.get('path'), e.get('sha256'))
    return pins


PINS = _manifest_pins()


def args_block(inputs, extra=None):
    """argv, env, versions, every input with sha256 and its manifest_v39 status (asserted equal where pinned)."""
    import flint
    try:
        import sympy
        sv = sympy.__version__
    except Exception:
        sv = None
    rec = {}
    for p in sorted(set(os.path.abspath(q) for q in inputs)):
        h = sha(p)
        if p in PINS:
            assert h in PINS[p], 'PIN MISMATCH vs manifest_v39: %s' % p
            st = 'pinned_v39_ok'
        else:
            st = 'not_pinned_v39'
        rec[p] = dict(sha256=h, manifest_v39=st)
    d = dict(argv=sys.argv, python=sys.version.split()[0], platform=platform.platform(), flint=flint.__version__, sympy=sv,
             env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'GATE_K0', 'CHART_BOX')}, manifest=dict(path=MANIFEST, sha256=sha(MANIFEST)),
             inputs=rec)
    if extra:
        d.update(extra)
    return d


def dump(name, obj):
    """atomic, sorted keys, no timing fields (timing goes to <name>.timing.json); returns sha256"""
    path = os.path.join(OUT, name)
    if isinstance(obj, dict) and 'timing' in obj:
        obj = dict(obj)
        tm = obj.pop('timing')
        with open(path[:-5] + '.timing.json', 'w') as f:
            json.dump(tm, f, sort_keys=True)
    tmp = path + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write('\n')
    os.replace(tmp, path)
    return sha(path)


# ------------------------------------------------------------- decimal rounding (outward), exact
def rup(x, sig=6):
    """smallest decimal with `sig` significant digits that is >= x (x: Fraction/float/str/arb-upper as float); returns Fraction"""
    x = Fraction(x) if not isinstance(x, Fraction) else x
    if x <= 0:
        raise ValueError('rup expects x > 0')
    d = Decimal(x.numerator) / Decimal(x.denominator)
    e = d.adjusted() - sig + 1
    q = Decimal(1).scaleb(e)
    r = (d / q).to_integral_value(rounding=ROUND_CEILING) * q
    fr = Fraction(r)
    while fr < x:                      # guard against decimal-division rounding
        r += q; fr = Fraction(r)
    return fr


def rdn(x, sig=6):
    x = Fraction(x) if not isinstance(x, Fraction) else x
    d = Decimal(x.numerator) / Decimal(x.denominator)
    e = d.adjusted() - sig + 1
    q = Decimal(1).scaleb(e)
    r = (d / q).to_integral_value(rounding=ROUND_FLOOR) * q
    fr = Fraction(r)
    while fr > x:
        r -= q; fr = Fraction(r)
    return fr


def dec(fr):
    """short decimal string of a Fraction that is a terminating decimal"""
    d = Decimal(fr.numerator) / Decimal(fr.denominator)
    s = format(d.normalize(), 'e') if (abs(d) < Decimal('1e-3') or abs(d) >= Decimal('1e6')) else format(d.normalize(), 'f')
    assert Fraction(Decimal(s)) == fr, (s, fr)
    return s


def farb(fr):
    fr = Fraction(fr)
    return arb(fr.numerator) / arb(fr.denominator)


def aupper_frac(a):
    """exact Fraction >= every point of the arb ball a (outward: one ulp above the double upper bound)"""
    a = arb(a)
    assert a.is_finite()
    return Fraction(math.nextafter(float(a.upper()), math.inf))


def alower_frac(a):
    a = arb(a)
    assert a.is_finite()
    return Fraction(math.nextafter(float(a.lower()), -math.inf))


def fstr(fr, n=12):
    return '%.*e' % (n, float(fr))


def lean_defs(path):
    """`def NAME : ℝ := LIT` lines of a Lean file -> {NAME: Fraction(LIT)}"""
    import re
    out = {}
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\s*def\s+(\w+)\s*:\s*ℝ\s*:=\s*([0-9.eE+\-]+)\s*$', line)
        if m:
            out[m.group(1)] = Fraction(Decimal(m.group(2)))
    return out
