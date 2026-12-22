"""Decision-mode branch and bound: certifies  rate(cell) <= TARGET  for the cells of the CURRENT Lean tables (Cells/Table.lean A15, A125: rate table rows;
HJW/Defs.lean: optionU, tail) with the verifier functions evaluated at the NEW constants (the JSON files seen in this mount namespace).
Same bounding functions as verifier/bb.py (natural interval extension, mean-value form, qcut radial truncation, find_qstar), but a box is discarded only when
its certified upper bound is <= TARGET (outward: TARGET = largest double <= the Lean literal); no tolerance is used, so an empty stack proves the bound.
A certified point value above TARGET disproves it.   usage (inside chain namespace): decide.py OUT.json   env as verifier/run_v4c.sh"""
import sys, os, json, re, time, math, hashlib
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
V = '/home/claude/s1spec/step3nl_v4c/verifier'; sys.path.insert(0, V)
import numpy as np, bb, rhs_iv as R, constants as K
from ival import P, fd, fu
LEANT = os.environ.get('LEAN_TABLE', '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/Cells/Table.lean'); LEANH = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/HJW/Defs.lean'
def dn_d(q):
    x = float(q); return x if Fr(x) <= q else math.nextafter(x, -math.inf)
def up_d(q):
    x = float(q); return x if Fr(x) >= q else math.nextafter(x, math.inf)
def decide(a_hi, Llo, Lhi, target, floors, chunk=15000, maxeval=40_000_000, minw=1e-9, seeds=None):
    al = P(np.float64(0.0), np.float64(fu(a_hi))); alp = P(al.hi, al.hi)
    sl, sh = bb._s_pts(Llo, Lhi); qs = bb.find_qstar(al, sl, sh, floors); span = np.array([1, 1, 1, 1, qs])
    lb, best, nev = bb._cem(alp, sl, sh, qs, floors, seeds, iters=4)
    if lb > target: return dict(ok=False, reason='point value above target', lb=float(lb), best=[float(x) for x in best])
    stack = [(np.zeros((1, 5)), np.concatenate([np.ones((1, 4)), [[qs]]], axis=1))]; nb = 0
    while stack:
        lo, hi = stack.pop()
        if len(lo) > chunk: h = len(lo) // 2; stack.append((lo[h:], hi[h:])); lo, hi = lo[:h], hi[:h]
        lo, hi = bb.qcut(al, sl, sh, lo, hi, floors); nb += len(lo)
        ub = bb.plain_rate(al, sl, sh, lo, hi, floors)[1]; nev += len(lo); assert np.all(np.isfinite(ub))
        k = ub > target
        if not k.any(): continue
        lo, hi, ub = lo[k], hi[k], ub[k]
        m, phi = bb.mvf_rate_ub(al, sl, sh, lo, hi, floors); nev += 2 * len(lo); u2 = np.minimum(ub, m); k = u2 > target
        if not k.any(): continue
        lo, hi, phi = lo[k], hi[k], phi[:, k]
        if (((hi - lo) / span).max(axis=1) <= minw).any() or nev > maxeval: return dict(ok=False, reason='budget', nev=int(nev), lb=float(lb))
        stack.append(bb._split_phi(lo, hi, span, phi))
    return dict(ok=True, lb_point=float(lb), room_abs=float(target - lb), qstar=float(qs), nboxes=int(nb), nev=int(nev))
def table(tag, src):
    blk = src.split('namespace ' + tag)[1].split('end ' + tag)[0]
    v = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^def (\w+) : ℚ := ([-+0-9.eE]+)\s*$', blk, re.M)}
    cells = [tuple(v[x] for x in m.group(2).split(', ')) for m in re.finditer(r'def (cell\d+) : Cell := ⟨(.*?)⟩', blk)]
    return v, cells
src = open(LEANT, encoding='utf-8').read().replace('\r\n', '\n'); res = {}
def run(name, *a, **k):
    t = time.time(); r = decide(*a, **k); r['args'] = [float(x) for x in a[:4]] + [bool(a[4])]; r['secs'] = round(time.time() - t, 1); res[name] = r
    print(name, {x: r[x] for x in r if x not in ('best', 'args')}, flush=True); return r
for tag in ('A15', 'A125'):
    v, cells = table(tag, src)
    for i, (aup, lo, hi, U) in enumerate(cells): run(f'{tag}/cell{i}', up_d(aup), dn_d(lo), up_d(hi), dn_d(U), True)
    an = [x for x in v if x.startswith('an_')]; print(an)
    run(f'{tag}/anchor', up_d(v['an_astar']), dn_d(v['an_lo']), up_d(v['an_hi']), dn_d(v['an_Us'] if 'an_Us' in v else v['an_U']), False)
h = open(LEANH, encoding='utf-8').read().replace('\r\n', '\n'); hv = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^def (\w+) : ℚ := ([-+0-9.eE]+)\s*$', h, re.M)}
R.set_theta(0.05); R.set_mode(0.2, True)
for nm, a, L, r1 in (('HJW/optionU', 'aU', 'LU', 'r1U'), ('HJW/anchor', 'aT', 'LT', 'r1T')):
    L_ = up_d(hv[L]); r = run(nm, up_d(hv[a]), L_, L_, dn_d(hv[r1]), True)
    # radial test of HJWCertN at q = 256: POS/s^2 <= (1-delta)(1-theta)/2 q^2 (radial_factor is the lower-rounded product)
    sl, sh = bb._s_pts(L_, L_); al = P(np.float64(0.0), np.float64(fu(up_d(hv[a])))); q = 256.0
    p = float(bb.pos_norm_hi(al, sl, sh, np.array([[0, 0, 0, 0, q]]), np.array([[1, 1, 1, 1, q]]), True)[0]); res[nm]['radial'] = dict(pos=p, bound=0.5 * q * q * 0.999 * R.radial_factor(), ok=bool(p <= 0.5 * q * q * 0.999 * R.radial_factor()))
    print(nm, res[nm]['radial'])
R.set_theta(0.0); R.set_mode(0.0, False)
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest(); S = K.SRC
ins = [LEANT, LEANH, os.path.abspath(__file__)] + [f'{V}/{f}' for f in ('constants.py', 'rhs_iv.py', 'bb.py', 'ival.py')] + [f'{S}/v4cert/out/constants_v4.json', f'{S}/cubic_E0fine_0.001_0.01_0.01.json'] + [f'{S}/v4bcert/out/{f}' for f in ('e0v4b_constants.json', 'r2_strip_ibp.json', 'e2v4b_constants.json', 'strip_cubic_v4c.json')]
ok = all(r['ok'] and r.get('radial', {'ok': True})['ok'] for r in res.values())
json.dump(dict(all_ok=ok, cells=res, args=dict(argv=sys.argv, env={k: os.environ.get(k) for k in ('NEW', 'V4B', 'V4C', 'THETA', 'ADD', 'FIX', 'S0V', 'S1V', 'DELTA', 'MOD', 'MODA', 'ETA', 'FLUX0', 'FLUX2')}, inputs={p: sha(p) for p in ins})), open(sys.argv[1], 'w'), indent=1)
print('ALL OK' if ok else 'SOME FAIL')
