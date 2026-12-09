"""Common helpers of W3P (copied from the chart addendum stage (adapted from TAKEOVER/GATES/tools/gcommon.py; copied so the stage is self-contained).
sha256, manifest_v39 pin lookup, args block (asserts pinned inputs equal their manifest pins), exact decimal handling, Lean literal parsing,
deterministic atomic JSON dump (timing fields go to a separate *.timing.json)."""
import os, sys, json, hashlib, platform, math, re, subprocess
from fractions import Fraction
from decimal import Decimal, ROUND_CEILING, getcontext
from flint import arb

getcontext().prec = 80
STAGE = '/home/claude/s1spec/writeup/lean_wp/TAKEOVER/W3P'
OUT = os.path.join(STAGE, 'out')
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


def git_head(repo):
    try:
        return subprocess.run(['git', '-C', repo, 'rev-parse', 'HEAD'], capture_output=True, text=True, timeout=60).stdout.strip()
    except Exception as ex:
        return 'unavailable: %r' % ex


def args_block(inputs, required_pinned):
    """argv, env, versions, every input with sha256 and manifest_v39 status. Pinned inputs are asserted equal to the pin;
    every path in `required_pinned` must be pinned (asserted)."""
    import flint, sympy
    rec = {}
    for p in sorted(set(os.path.abspath(q) for q in inputs)):
        h = sha(p)
        if p in PINS:
            assert h in PINS[p], 'PIN MISMATCH vs manifest_v39: %s' % p
            st = 'pinned_v39_ok'
        else:
            st = 'not_pinned_v39'
        rec[p] = dict(sha256=h, manifest_v39=st)
    for p in required_pinned:
        assert rec[os.path.abspath(p)]['manifest_v39'] == 'pinned_v39_ok', 'required pinned input not pinned: %s' % p
    return dict(argv=sys.argv, python=sys.version.split()[0], platform=platform.platform(), flint=flint.__version__, sympy=sympy.__version__,
                env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'NBOX')}, manifest=dict(path=MANIFEST, sha256=sha(MANIFEST)),
                lean_repo=dict(path=REPO, git_head=git_head(REPO), note='Lean files read as text (literals); their sha256 are in inputs; not pinned'),
                inputs=rec)


def dump(name, obj):
    path = os.path.join(OUT, name)
    if isinstance(obj, dict) and 'timing' in obj:
        obj = dict(obj)
        tm = obj.pop('timing')
        with open(path[:-5] + '.timing.json', 'w') as f:
            json.dump(tm, f, sort_keys=True, indent=1)
            f.write('\n')
    tmp = path + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write('\n')
    os.replace(tmp, path)
    return sha(path)


# ------------------------------------------------------------- exact numbers
def lit_frac(s):
    """Lean real literal text -> exact Fraction: decimal 'd', or 'p / q' with decimal p, q."""
    s = s.strip()
    m = re.fullmatch(r'([0-9.eE+\-]+)\s*/\s*([0-9.eE+\-]+)', s)
    if m:
        return Fraction(Decimal(m.group(1))) / Fraction(Decimal(m.group(2)))
    return Fraction(Decimal(s))


def farb(fr):
    """exact Fraction -> arb ball containing it (exact if dyadic, else radius ~2^-prec)"""
    fr = Fraction(fr)
    return arb(fr.numerator) / arb(fr.denominator)


def aupper_frac(a):
    """exact Fraction >= every point of the arb ball a (outward: one ulp above the double upper bound)"""
    a = arb(a)
    assert a.is_finite()
    return Fraction(math.nextafter(float(a.upper()), math.inf))


def rup(x, sig=6):
    """smallest decimal with `sig` significant digits that is >= x > 0 (exact); Fraction"""
    x = Fraction(x)
    assert x > 0
    d = Decimal(x.numerator) / Decimal(x.denominator)
    q = Decimal(1).scaleb(d.adjusted() - sig + 1)
    r = (d / q).to_integral_value(rounding=ROUND_CEILING) * q
    while Fraction(r) < x:
        r += q
    while Fraction(r - q) >= x:
        r -= q
    return Fraction(r)


def lean_defs(path):
    """`def NAME : ℝ := LIT` lines (LIT decimal or p / q) -> {NAME: Fraction}"""
    out = {}
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\s*def\s+(\w+)\s*:\s*ℝ\s*:=\s*([0-9.eE+\-]+(?:\s*/\s*[0-9.eE+\-]+)?)\s*$', line)
        if m:
            out[m.group(1)] = lit_frac(m.group(2))
    return out


def lean_struct_fields(path, header):
    """fields `NAME := LIT` of the structure instance starting at line `header` (e.g. 'def eiC : EIC where') -> {NAME: Fraction}"""
    out = {}; inside = False
    for line in open(path, encoding='utf-8'):
        if line.startswith(header):
            inside = True; continue
        if inside:
            if line.strip() == '' or not line.startswith('  '):
                if out:
                    break
                continue
            m = re.match(r'\s+(\w+)\s*:=\s*([0-9.eE+\-]+(?:\s*/\s*[0-9.eE+\-]+)?)\s*(--.*)?$', line)
            if m:
                out[m.group(1)] = lit_frac(m.group(2))
    return out


def fl(fr):
    return float(Fraction(fr))
