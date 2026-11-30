"""UNITM_S2 gate G1, part B: numeric replay of the NlPair certificate (ibp_run.py, n8) with the Lean literals.

Replays exactly the box loop of step3nl_v4c/agent_mod/ibp/ibp_run.py (same imports, same order, same precision, same
boxes from ibp_boxes.boxes(), same cells NC = 8, same alpha ball 5e-4, eta 0.02), but
  * keeps every accumulated node as an arb ball and exports its UPPER endpoint EXACTLY (as a dyadic rational, string
    "man*2^exp" and a 25-digit decimal rounded up), not float(z.upper()) (RM1b F-3: round to nearest);
  * compares each node with the Lean literal of ModM/Const.lean `modC` (exact Fraction of the decimal string):
    room = lit - upper, rel = room / upper;
  * checks that float(upper) reproduces the pinned JSON value (run_0.0005_0.02_n8.json / mod_ibp.json) bit for bit.
Nothing is written into the proof tree; output goes to the path given as argv[1].   nice 19, < 800 MB.

Node list (61): m_i (3, = sqrt(sum W |kap_i|^2), non-strip boxes), offdiag_ab, core gam (18), core M1..M3 (9),
strip_L1 gam (18), strip_L1 M1..M3 (9), L1k_strip_i (3).
The true H: the run evaluates H = (G^-1)^T in arb from the certified Gram boxes (ibp_consts), so every true H is inside;
the Lean fields are stated with the true H (DESIGN D2).
"""
import sys, os, json, time, hashlib, re, platform
from fractions import Fraction
T0 = time.time()
OUT = sys.argv[1]
IBP = '/home/claude/s1spec/step3nl_v4c/agent_mod/ibp'
IBP_RUN_DIR = '/home/claude/s1spec/step3nl/agent_mod/ibp'      # the directory ibp_run.py was run in (identical files)
CONST = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/ModM/Const.lean'
sys.path.insert(0, IBP)
from flint import arb, ctx
import flint
ctx.prec = 150                               # as ibp_run.py line 4
from ibp_gen import linf as LinF, coeff as CoefF, remf as RemF
import ibp_consts as K
import ibp_boxes as BX
PREC_AFTER_IMPORT = ctx.prec
ALPHA1 = 0.0005; ETA = 0.02; NC = 8
AL = arb(0, ALPHA1)
mag = lambda z: arb(abs(z).upper())
def mx(a, b): return a if a.upper() >= b.upper() else b
CN = ['00', '01', '11', '02', '12', '22']
comps = ['a', 'b', 'beta']
def newagg(): return {i: {'gam': {c: arb(0) for c in CN}, 'M3': arb(0), 'M2': arb(0), 'M1': arb(0)} for i in range(3)}
core = newagg(); strip = newagg()
sq_i = [arb(0) for _ in range(3)]; off_ab = arb(0); L1k_i = [arb(0) for _ in range(3)]
nb = 0; nstrip = 0
LIMIT = int(os.environ.get('G1_LIMIT', '0'))
for b in BX.boxes():
    nb += 1
    if LIMIT and nb > LIMIT: break
    k_, m_, p_, q_ = b['k'], b['m'], b['p'], b['q']
    ps, hh = b['ps'], b['hh']
    a = [AL * ps[i] + AL * AL * hh[i] for i in range(5)]
    alb = 1 - k_ * a[0]; Jb = 1 / (alb * alb + a[1] * a[1]).sqrt()
    cc = CoefF(k_, m_, p_, q_, *a, alb, Jb)
    cells = []
    for ci in range(NC):
        for cj in range(NC):
            w0 = arb(-ETA + (2 * ci + 1) * ETA / NC, ETA / NC * (1 + 1e-12)); w1 = arb(-ETA + (2 * cj + 1) * ETA / NC, ETA / NC * (1 + 1e-12))
            alf = 1 - k_ * (a[0] + w0); Jf = 1 / (alf * alf + (a[1] + w1) * (a[1] + w1)).sqrt()
            cells.append(RemF(k_, m_, p_, q_, *a, w0, w1, alf, Jf, alb, Jb))
    kap = []
    for j in (1, 2, 3):
        Y = b['psih'][j]
        kap.append(LinF(*Y, *a, *ps, *hh, AL, k_, m_, p_, q_, alb, Jb)['LamA'])
    isstrip = b['strip']; W = b['w']
    nstrip += bool(isstrip)
    kap_i = [sum((K.H[i][j] * kap[j] for j in range(3)), arb(0)) for i in range(3)]
    if not isstrip:
        for i in range(3): sq_i[i] += W * mag(kap_i[i]) * mag(kap_i[i])
        off_ab += W * mag(kap_i[0]) * mag(kap_i[1])
    else:
        for i in range(3): L1k_i[i] += W * mag(kap_i[i])
    for i in range(3):
        Z = [sum((K.H[i][j] * b['psih'][j + 1][r] for j in range(3)), arb(0)) for r in range(3)]
        for c in CN:
            g = sum((Z[r] * cc[f'c{c}_{r}'] for r in range(3)), arb(0)); gm = mag(g)
            if isstrip: strip[i]['gam'][c] += W * gm
            elif gm.upper() > core[i]['gam'][c].upper(): core[i]['gam'][c] = gm
        for nm, pre, n in (('M3', 't3', 4), ('M2', 't2', 3), ('M1', 't1', 2)):
            best = arb(0)
            for tt in cells:
                for s in range(n):
                    best = mx(best, mag(sum((Z[r] * tt[f'{pre}_{s}_{r}'] for r in range(3)), arb(0))))
            if isstrip: strip[i][nm] += W * best
            elif best.upper() > core[i][nm].upper(): core[i][nm] = best
    if nb % 500 == 0: print(nb, f"[{time.time()-T0:.0f}s]", flush=True)

def up_exact(z):
    """exact upper endpoint of an arb ball as a Fraction"""
    u = z.upper(); m, e = u.mid().man_exp()
    m, e = int(m), int(e)
    return Fraction(m) * (Fraction(2) ** e)
nodes = {}   # name -> (lean field, arb, pinned json key)
for i, c in enumerate(comps):
    nodes[f'm_i.{c}'] = (f'mI{i}', sq_i[i].sqrt(), ('run', f'm_i.{c}'))
nodes['offdiag_ab'] = ('offab', off_ab, ('run', 'offdiag_ab'))
for i, c in enumerate(comps):
    for cn in CN: nodes[f'core.{c}.gam.{cn}'] = (f'gq{i}_{cn}', core[i]['gam'][cn], ('run', f'core.{c}.gam.{cn}'))
    for nm in ('M1', 'M2', 'M3'): nodes[f'core.{c}.{nm}'] = (f'Mc{i}_{nm[1]}', core[i][nm], ('run', f'core.{c}.{nm}'))
for i, c in enumerate(comps):
    for cn in CN: nodes[f'strip.{c}.gam.{cn}'] = (f'sg{i}_{cn}', strip[i]['gam'][cn], ('mod', f'alpha_max_5e-4.strip.{c}.quad_gamma_L1.{cn}'))
    for nm in ('M1', 'M2', 'M3'): nodes[f'strip.{c}.{nm}'] = (f'sM{i}_{nm[1]}', strip[i][nm], ('mod', f'alpha_max_5e-4.strip.{c}.cubic_{nm}_L1'))
    nodes[f'strip.{c}.lin'] = (f'sl{i}', L1k_i[i], ('mod', f'alpha_max_5e-4.strip.{c}.linear_alpha_S0'))

# Lean literals
src = open(CONST).read()
body = src[src.index('def modC : ModC where'):]
lit = dict(re.findall(r'^\s+(\w+) := (-?[0-9.]+(?:e-?[0-9]+)?)\s*$', body, re.M))
RUN = json.load(open(os.path.join(IBP, 'run_0.0005_0.02_n8.json'))); MODJ = json.load(open(os.path.join(IBP, 'mod_ibp.json')))
def getk(d, key):
    for part in key.split('.') if not key.startswith('alpha_max') else ['alpha_max_5e-4'] + key[len('alpha_max_5e-4.'):].split('.'):
        d = d[part]
    return d
res = {}; allok = True
for name, (fld, z, (src_, key)) in nodes.items():
    U = up_exact(z); L = Fraction(lit[fld]); room = L - U
    pinned = getk(RUN if src_ == 'run' else MODJ, key)
    rep = float(z.upper()) == pinned
    ok = room >= 0 and z.is_finite()
    allok &= ok
    res[name] = dict(lean_field=fld, lean_literal=lit[fld], cert_upper_float=float(z.upper()), cert_upper_exact_dyadic=f"{U.numerator}/{U.denominator}",
                     room=float(room), rel_room=(float(room / U) if U != 0 else None), ok=bool(ok), reproduces_pinned=bool(rep), pinned=pinned,
                     pinned_source=('run_0.0005_0.02_n8.json' if src_ == 'run' else 'mod_ibp.json') + ':' + key)
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
inputs = [os.path.join(IBP, f) for f in ('ibp_gen.py', 'ibp_boxes.py', 'ibp_consts.py', 'ibp_run.py', 'run_0.0005_0.02_n8.json', 'mod_ibp.json', 'ibp_sym.py', 'ibp_codegen.py')]
inputs += [os.path.join(IBP_RUN_DIR, f) for f in ('ibp_gen.py', 'ibp_boxes.py', 'ibp_consts.py')]
inputs += ['/home/claude/s1spec/step3/outA5.txt', '/home/claude/s1spec/step3nl/agent_mod/mod_gram.py', '/home/claude/s1spec/step3nl/agent_mod/gram8_g1s4.json',
           '/home/claude/s1spec/step3nl/agent_mod/lemma/lem_integrals.json', '/home/claude/s1spec/step3nl/agent_mod/lemma/lyap_extra.json',
           '/home/claude/s1spec/step3nl/psi3ip.json', '/home/claude/s1spec/step3/lyap_consts2.json', '/home/claude/s1spec/step3nl/agent_int/v3/c4fun.py', CONST]
out = dict(args=dict(argv=sys.argv, script=os.path.abspath(__file__), script_sha256=sha(os.path.abspath(__file__)), python=sys.version.split()[0],
                     flint=flint.__version__, platform=platform.platform(), nice=os.nice(0), env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'OMP_NUM_THREADS', 'G1_LIMIT')},
                     inputs={p: sha(p) for p in inputs}, prec_after_import=PREC_AFTER_IMPORT, alpha1=ALPHA1, eta=ETA, NC=NC),
           nboxes=nb, nstrip=nstrip, all_ok=bool(allok), n_nodes=len(res),
           all_reproduce_pinned=all(v['reproduces_pinned'] for v in res.values()),
           min_rel_room=min((v['rel_room'] for v in res.values() if v['rel_room'] is not None)), nodes=res)
json.dump(out, open(OUT, 'w'), indent=1, sort_keys=True)
print("all_ok", allok, "reproduce", out['all_reproduce_pinned'], "min_rel_room", out['min_rel_room'], f"[{time.time()-T0:.0f}s]")
