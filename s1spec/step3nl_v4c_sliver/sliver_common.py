"""V-1 sliver stage (tag v4c_sliver): common helpers.  New files only; reads pinned inputs, writes only under
/home/claude/s1spec/step3nl_v4c_sliver/.

The sliver mechanism (R_K6 V-1, RC1 2.4).  The sigma-box certificates of fin13v4c split the x-axis at breakpoints x0 and start
the segment right of x0 at sa = sig_of_x(x0) = smallest double >= x0 + ST.upper() (ST = tip enclosure, width 9.44e-10).
A box [sa, sb] bounds the profile by hstail.profile_bounds(sa) (valid for sigma >= sa) and takes x in X = [dn(sa - ST.hi),
up(sb - ST.lo)].  For the true tip t in ST the points x in [x0, sa - t) have sigma = x + t < sa, so the segment right of x0
does not certify them; they are certified (if at all) by the last box LEFT of x0, with the left segment's parameters.

Sliver box at x0 (this stage): sigma in [slo, sa], slo = a double <= x0 + ST.lower() (asserted in arb), built by the
certificate's OWN make_box(slo, sa) (so profile bounds = profile_bounds(slo), q-ball, sig exactly as in the certificate),
then the x-ball is clipped on the left to X = [x0, up(sa - ST)] (xa := x0).  Every true point (x, sigma = x + t) with
x in [x0, sa - t] has sigma in [x0 + t, sa] in [slo, sa] and x in [x0, sa - ST.lo] in X.  Clipping only removes x < x0,
which the quantity on the zone right of x0 does not need; x-dependent parameters chosen from b.xa (state boxes) then take
the right-hand value at x0.
"""
import os, sys, json, hashlib, math, platform
sys.dont_write_bytecode = True
HERE = '/home/claude/s1spec/step3nl_v4c_sliver'
V4C = '/home/claude/s1spec/step3nl_v4c'
MANIFEST = '/home/claude/s1spec/step4/p2/out_v38/FINAL_manifest_v38.json'
MANIFEST_SHA = 'be909bbf'          # prefix as recorded in CLAUDE.md (manifest_v38)
CONSTV4 = f'{V4C}/v4cert/out/constants_v4.json'
SUMS = f'{V4C}/SHA256SUMS_v4c'
UP, DN = math.inf, -math.inf

def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()

def _pins():
    """path -> list of (source, sha256) from: manifest_v38 (any stage input/output), constants_v4.json args.inputs
    (itself pinned in manifest_v38; step3nl_v4 paths mapped to the byte-identical step3nl_v4c copies), c4_hardy.json and
    c2_t3d.json args.inputs (pinned through constants_v4), and the v4c tree list SHA256SUMS_v4c."""
    P = {}
    def add(p, s, src): P.setdefault(os.path.normpath(p), []).append((src, s))
    msha = sha(MANIFEST); assert msha.startswith(MANIFEST_SHA), ('manifest_v38 hash', msha)
    M = json.load(open(MANIFEST))
    def walk(o):
        if isinstance(o, dict):
            if 'path' in o and 'sha256' in o and isinstance(o['path'], str): add(o['path'], o['sha256'], 'manifest_v38')
            for v in o.values(): walk(v)
        elif isinstance(o, list):
            for v in o: walk(v)
    walk(M)
    def from_args(f, tag):
        for p, s in json.load(open(f))['args']['inputs'].items():
            add(p.replace('/step3nl_v4/', '/step3nl_v4c/'), s, tag)
    assert any(s == sha(CONSTV4) for _, s in P.get(CONSTV4, [])), 'constants_v4.json not pinned by manifest_v38'
    from_args(CONSTV4, 'constants_v4.args')
    for f in (f'{V4C}/v4cert/out/c4_hardy.json', f'{V4C}/v4cert/out/c2_t3d.json', f'{V4C}/v4cert/out/c3_modx.json'):
        assert any(s == sha(f) for _, s in P.get(f, [])), ('not pinned via constants_v4', f)
        from_args(f, os.path.basename(f) + '.args')
    for line in open(SUMS):
        s, rel = line.split(None, 1); rel = rel.strip()
        if rel.startswith('./'): add(os.path.join(V4C, rel[2:]), s, 'SHA256SUMS_v4c')
    return P, msha

def check_pins(paths):
    """sha256 of every path; asserted equal to every pin found for it; returns {path: dict(sha, pinned_by)}"""
    P, msha = _pins(); out = {}
    for p in sorted(set(os.path.normpath(x) for x in paths)):
        s = sha(p); src = P.get(p, [])
        bad = [(a, b) for a, b in src if b != s]
        assert not bad, ('PIN MISMATCH', p, s, bad)
        out[p] = dict(sha256=s, pinned_by=sorted(set(a for a, _ in src)))
    return out, msha

def loaded_files():
    """every python source / data module loaded from /home/claude (for the args block)"""
    fs = set()
    for m in list(sys.modules.values()):
        f = getattr(m, '__file__', None)
        if f and f.startswith('/home/claude/') and not f.startswith(HERE): fs.add(os.path.abspath(f))
    return fs

def args_block(inputs):
    import flint, sympy
    ins = set(inputs) | loaded_files()
    pins, msha = check_pins(ins)
    own = {p: sha(p) for p in sorted([os.path.abspath(sys.argv[0]), os.path.join(HERE, 'sliver_common.py')])}
    return dict(argv=sys.argv, env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE', 'SLIVER_OUT')},
                python=platform.python_version(), flint=flint.__version__, sympy=sympy.__version__, manifest_v38=dict(path=MANIFEST, sha256=msha),
                inputs=pins, unpinned=sorted(p for p, d in pins.items() if not d['pinned_by']), scripts=own)

def outdir():
    d = os.environ.get('SLIVER_OUT'); assert d and os.path.abspath(d).startswith(HERE + '/'), 'SLIVER_OUT must lie inside ' + HERE
    os.makedirs(d, exist_ok=True); return d

def dump(name, obj):
    p = os.path.join(outdir(), name)
    with open(p, 'w') as f: json.dump(obj, f, indent=1, sort_keys=True)
    return sha(p)

def slo_of(x0, ST):
    """a double slo with slo <= x0 + ST.lower()  (asserted in arb)"""
    from flint import arb
    L = (arb(x0) + ST).lower()
    s = math.nextafter(float(L.mid()), DN)
    while not (arb(s) <= L): s = math.nextafter(s, DN)
    assert arb(s) <= L and s >= 8.0, (x0, s)        # profile tail theorem base point S = 8 (lintail2.S)
    return s

def sliver_box(mod, x0):
    """sliver box of the certificate module `mod` (exposing make_box, sig_of_x, ST, up, I) at the breakpoint x0"""
    from flint import arb
    sa = mod.sig_of_x(x0); slo = slo_of(x0, mod.ST)
    assert slo < sa
    b = mod.make_box(slo, sa)                       # certificate's own box: sig = [slo, sa], profile_bounds(slo)
    assert b.xa <= x0 <= b.xb
    b.xa = x0; b.xc = 0.5 * (b.xa + b.xb); b.X = mod.I(b.xa, b.xb)
    # coverage claim, asserted: x in [x0, sa - t] for all t in ST is inside X; sigma = x + t inside [slo, sa]
    assert arb(b.xb) >= (arb(sa) - mod.ST).upper() and arb(slo) <= (arb(x0) + mod.ST).lower()
    return b, dict(x0=x0, sigma_lo=slo, sigma_hi=sa, x_hi=b.xb, x_len_upper=mod.up(arb(b.xb) - arb(x0)),
                   sigma_lo_hex=slo.hex(), sigma_hi_hex=sa.hex())

def le(a, b):
    """a <= b for python floats (exact comparison of doubles).  margin = b/a for a > 0 (sliver bound positive),
    = a/b when both are negative (lower bounds stored as sup of minus the quantity, e.g. -mu1), else None"""
    if a > 0: mg = b / a
    elif a < 0 and b < 0: mg = a / b
    else: mg = None
    return dict(sliver=a, used=b, ok=bool(a <= b), margin=mg)

def right_end(mod, x1, sb_last):
    """right end x1 of a segment list is covered: sb_last = sig_of_x(x1) and sb_last - t >= x1 for every t in ST (asserted)"""
    from flint import arb
    assert sb_last == mod.sig_of_x(x1) and (arb(sb_last) - mod.ST).lower() >= arb(x1), (x1, sb_last)
    return dict(x1=x1, sigma_last=sb_last, covered=True)
