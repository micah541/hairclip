"""Certified check of the `rate` field of P1X.P1Data for a RUNDIR of drive.py (stored s_IIIII.json / s_IIIII.pkl.z; read only).
usage: check_rate.py RUNDIR OUTDIR [--slabs 3,7,40-44] [--sub 0,5] [--summary] [--pilot]
One line per slab in OUTDIR/rate_results.jsonl; finished slabs (same json sha256, ok) are skipped on resume.
OUTDIR/rate_summary.json: `ok` is true only if final.json exists, the slabs 0..n-1 chain from 0 to sigma96_q exactly, and every sub-piece of
every slab passed.  Nothing is imported from P1X, R_P1X or step4."""
import sys, os, json, zlib, pickle, hashlib, time, re, resource, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import rate_own as R
LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
sha = lambda b: hashlib.sha256(b).hexdigest()
rd = lambda p: open(p, 'rb').read()
fr_dy = lambda d: Fr(int(d[0])) * Fr(2) ** int(d[1])
CODE = sha(rd(os.path.abspath(__file__)) + rd(R.__file__))

def lean_tokens():
    sq = lambda s: re.sub(r'\s+', ' ', s)
    L0, Ch, Mn, Tm = (sq(open(LEAN + 'P1X/' + f, encoding='utf8').read()) for f in ('Level0.lean', 'Chain.lean', 'Main.lean', 'Time.lean'))
    for t, s in ((L0, 't0 : t 0 = 0 tn : t n = π mono : ∀ c < n, t c ≤ t (c + 1) cont : ∀ i j, ContinuousOn (P i j) (Icc 0 π) '
                      'der : ∀ c < n, ∀ x ∈ Ioo (t c) (t (c + 1)), ∀ i j, HasDerivAt (P i j) (dP i j x) x '
                      'form : ∀ c < n, ∀ x ∈ Ioo (t c) (t (c + 1)), ∀ (y : Fin 4 → ℝ) (v : ℝ), '
                      '-(1 - ε) * v ^ 2 - (k 0 x ^ 2 * y 0 + 2 * k 1 x * y 2) * v + (loc k x - μ) * y 0 ^ 2 + qP dP x y '
                      '+ ∑ i, ∑ j, P i j x * (![y 1, v, k 0 x * y 0, y 2] i * y j + y i * ![y 1, v, k 0 x * y 0, y 2] j) ≤ 0 '
                      'left : ∀ y : Fin 4 → ℝ, y 0 = 0 → y 3 = 0 → qP P 0 y ≤ 0 right : ∀ y : Fin 4 → ℝ, y 0 = 0 → y 3 = 0 → 0 ≤ qP P π y'),
                 (L0, 'def mm (t : ℕ → ℝ → ℝ) : ℝ := (I0 fun x => t 1 x ^ 2) / π'),
                 (L0, 'def loc (k : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := k 1 x ^ 2 / 2 + k 0 x * k 2 x + mm k / 2'),
                 (Ch, 'rate : ∀ i < n, ∀ σ ∈ Ioo (t i) (t (i + 1)), ∃ (m : ℕ) (g : ℕ → ℝ) (P dP : Fin 4 → Fin 4 → ℝ → ℝ), Rate (fun j => kj (c i) j σ) ε (N i).μ m g P dP'),
                 (Mn, 'run : Run (1 / 1024) n t c cs N'),
                 (Tm, 'fun j σ x => (if j = 0 then 1 else 0) + u (j + 1) σ x')):
        assert s in t, 'Lean text changed: ' + s[:60]
    assert R.EPS_DEN == 1024
    m = re.search(r'def sigma96_q : ℚ := (\d+) / (\d+)', open(LEAN + 'Cert4Split/End96Data.lean', encoding='utf8').read())
    return Fr(int(m[1]), int(m[2]))

# (time split, x step, slack)
TIGHT, FINE, BIG = (.005, .005, .02, .02, 3., 1., .003), (.003, .003, .01, .01, 5., 2., .002), (.02, .015, .06, .04, 3., 1., .01)
LAD = [(1, .16, R.DEFAULT), (1, .1, TIGHT), (1, .12, BIG), (2, .14, R.DEFAULT), (2, .1, TIGHT), (4, .14, R.DEFAULT), (4, .1, FINE), (8, .14, R.DEFAULT),
       (8, .1, FINE), (16, .14, R.DEFAULT), (16, .1, FINE), (32, .14, R.DEFAULT), (32, .1, FINE), (64, .14, R.DEFAULT), (64, .1, FINE)]
def grid_N(K): return max(4096, 1 << math.ceil(math.log2(110 * K)))
def piece(S, q, Q, mu, st):
    """certify Rate for every sigma of the closed sub-piece q of Q at rate mu.  Returns (ok, info)."""
    why = []; cache = {}
    for lv, (sp, step, sl) in enumerate(LAD):
        if lv < st['lv']: continue
        w = 9e9; cells = 0
        for r in range(sp):
            a = Fr(2 * (q * sp + r), Q * sp) - 1; b = Fr(2 * (q * sp + r + 1), Q * sp) - 1; N = max(st['N'], grid_N(st['K']) * (1 if step >= .1 else 2))
            if cache.get('k') != (a, b, N): S.timecell(a, b, N); cache['k'] = (a, b, N)
            st['K'] = S.Kx
            g, P, D, bl = R.riccati(S, mu, step, sl)
            if g is None: res = (False, 'float Riccati blow-up at x=%.4f' % bl)
            else: res = R.certify(S, mu, g, P, D)
            if not res[0]: why.append((lv, r, res[1])); break
            cells += res[1]['cells']; w = min(w, res[1]['worst'][0])
        else:
            return True, dict(level=lv, split=sp, cells=cells, worst=w)
    return False, why

PILOT = '--pilot' in sys.argv
def slab(rundir, k, only=None):
    t0 = time.time(); jb = rd(f'{rundir}/s_{k:05d}.json'); j = json.loads(jb); zb = rd(f'{rundir}/s_{k:05d}.pkl.z'); bad = []
    if j['i'] != k: bad.append('index')
    if sha(zb) != j['sha256']: bad.append('pkl sha256 differs from the record')
    pv = f'{rundir}/init.json' if k == 0 else f'{rundir}/s_{k-1:05d}.json'
    if j['prev_sha256'] != sha(rd(pv)): bad.append('prev_sha256 chain broken')
    s0, h, Q = fr_dy(j['s0']), fr_dy(j['h']), int(j['Q'])
    if k == 0: ok0 = s0 == 0
    else: p = json.loads(rd(pv)); ok0 = s0 == fr_dy(p['s0']) + fr_dy(p['h'])
    if not ok0: bad.append('start time')
    if not h > 0 or Q < 1: bad.append('h, Q')
    if len(j['N']) != Q or len(j['mu']) != Q: bad.append('number of N records')
    mus = [n.get('mu') for n in j['N']]
    if PILOT and mus[0] is None: mus = [float(m) for m in j['mu']]          # pilot data without N.mu: exercise only, never counted as ok
    if not all(isinstance(m, float) and math.isfinite(m) and m >= 0 for m in mus): bad.append('mu not a finite double >= 0')
    if mus != list(j['mu']): bad.append('N.mu differs from the slab record mu')
    out = dict(i=k, json_sha=sha(jb), code=CODE, Q=Q, bad=bad, s_end=str(s0 + h))
    if bad: out.update(ok=False, t=round(time.time() - t0, 1)); return out
    pr, CI = pickle.loads(zlib.decompress(zb)); del zb
    if len(CI) != j['K'] + 1 or len(CI[0]) != j['M']: bad.append('centre shape')
    S = R.Slab(CI, pr); del CI; st = dict(lv=0, N=0, K=60.); wmin = 9e9; cells = 0; sp = {}; Kmax = 0
    S.timecell(Fr(-1), Fr(-1) + Fr(2, Q), 4096); st['K'] = S.Kx
    for q in (range(Q) if only is None else [x for x in only if x < Q]):
        ok, info = piece(S, q, Q, mus[q], st)
        if not ok and st['lv']: st['lv'] = 0; ok, info = piece(S, q, Q, mus[q], st)
        if not ok: bad.append(dict(q=q, mu=mus[q], tries=[str(x) for x in info])); break
        wmin = min(wmin, info['worst']); cells += info['cells']; sp[info['level']] = sp.get(info['level'], 0) + 1; Kmax = max(Kmax, S.Kx)
        st['lv'] = max(0, info['level'] - 1) if q % 16 else 0
    out.update(ok=not bad and only is None and not PILOT, pilot=PILOT, all_sub=only is None, tested=Q if only is None else [x for x in only if x < Q], passed=sum(sp.values()),
               levels=sp, cells=cells, worst=wmin, K=round(Kmax, 3), M=j['M'], t=round(time.time() - t0, 1),
               rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
    return out

def summary(rundir, outdir, sig):
    n = 0
    while os.path.exists(f'{rundir}/s_{n:05d}.json'): n += 1
    rows = {}
    f = f'{outdir}/rate_results.jsonl'
    if os.path.exists(f):
        for l in open(f): r = json.loads(l); rows[r['i']] = r if r.get('all_sub', True) else rows.get(r['i'], r)
    good = [k for k in range(n) if k in rows and rows[k]['ok'] and rows[k]['json_sha'] == sha(rd(f'{rundir}/s_{k:05d}.json')) and rows[k]['code'] == CODE]
    done = os.path.exists(f'{rundir}/final.json')
    if done: done = json.loads(rd(f'{rundir}/final.json')).get('prev_sha256') == sha(rd(f'{rundir}/s_{n-1:05d}.json'))
    end = bool(n) and Fr(rows[n - 1]['s_end']) == sig if n and (n - 1) in rows else False
    s = dict(ok=bool(n and len(good) == n and done and end), slabs=n, passed=len(good), missing_or_failed=[k for k in range(n) if k not in good][:50],
             final_json_linked=done, ends_at_sigma96=end, sub_pieces=sum(rows[k]['Q'] for k in good), seconds=round(sum(rows[k]['t'] for k in good)), code=CODE)
    json.dump(s, open(f'{outdir}/rate_summary.json', 'w'), indent=1); return s

def main():
    a = sys.argv[1:]; rundir, outdir = a[0], a[1]; os.makedirs(outdir, exist_ok=True); sig = lean_tokens()
    if '--summary' not in a:
        opt = lambda f: a[a.index(f) + 1] if f in a else None
        n = 0
        while os.path.exists(f'{rundir}/s_{n:05d}.json'): n += 1
        L = range(n)
        if opt('--slabs'): L = [x for t in opt('--slabs').split(',') for x in (range(int(t.split('-')[0]), int(t.split('-')[-1]) + 1))]
        only = [int(x) for x in opt('--sub').split(',')] if opt('--sub') else None
        f = f'{outdir}/rate_results.jsonl'; have = {}
        if os.path.exists(f):
            for l in open(f): r = json.loads(l); have[(r['i'], r['json_sha'], r['code'])] = r['ok']
        for k in L:
            if have.get((k, sha(rd(f'{rundir}/s_{k:05d}.json')), CODE)): continue
            try: r = slab(rundir, k, only)
            except (ArithmeticError, AssertionError, ValueError, KeyError, TypeError, IndexError, zlib.error) as e: r = dict(i=k, json_sha=sha(rd(f'{rundir}/s_{k:05d}.json')), code=CODE, ok=False, bad=[repr(e)], t=0, Q=0, s_end='0')
            with open(f, 'a') as o: o.write(json.dumps(r) + '\n')
            q = dict(r); [q.pop(z, None) for z in ('json_sha', 'code', 's_end')]; print(json.dumps(q)[:900], flush=True)
    s = summary(rundir, outdir, sig); print(json.dumps(s)); return 0 if s['ok'] else 1
if __name__ == '__main__': sys.exit(main())
