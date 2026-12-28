"""check_run.py RUNDIR OUTDIR [--slabs a-b,c]   own check of all P1Data fields except `rate` (R_RATE), one line per slab, resumable.
Map run -> P1Data: piece i = (slab k, sub-piece q); t = s0_k + q h_k/Q_k (exact rationals); c i = centre of slab k as a function of sigma (cs i = its sigma-derivative);
N i = record N[q] with T = record T, s j = 0 for j >= 5; w i = w_k; [lo i, hi i] = end points of the ball Lsub[q]; beta, e from init.json; n = sum Q_k."""
import sys, os, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import own_lib as W
from own_lib import *
CODE = sha(rd(os.path.abspath(__file__)) + rd(W.__file__))

def load(R, k):
    jb = rd(f'{R}/s_{k:05d}.json'); zb = rd(f'{R}/s_{k:05d}.pkl.z'); return json.loads(jb), sha(jb), zb
def centre(zb):
    pr, CI = pickle.loads(zlib.decompress(zb))
    if not (isinstance(pr, int) and all(type(v) is int for r in CI for v in r)): raise ValueError('centre not integer')
    return pr, CI
def ballends(b):
    m = Fr(int(b[0])) * Fr(2) ** int(b[1]); r = Fr(int(b[2])) * Fr(2) ** int(b[3])
    if r < 0: raise ValueError('radius')
    return m - r, m + r
def beta_e(R):
    j = json.loads(rd(f'{R}/init.json')); return fr(j['beta_dyadic']), Fr(int(j['e_rational'][0]), int(j['e_rational'][1]))
def th0(LD, beta):
    v = [arb(0)] * max(n for n, _, _ in LD['g'])
    for n, m, e in LD['g']: v[n - 1] = v[n - 1] + dyv(m, e)
    v[1] = v[1] + A(beta); return v

def numbers(j, S, res, bad, info):
    """clauses about one slab: T, r0, r3, w2, mean, Arith, links, jumps between its sub-pieces"""
    Q = int(j['Q']); N = j['N']
    if not (len(N) == Q == len(j['Lsub']) and Q >= 1): bad.append('Q'); return
    T, w = S.l1(); ctx.prec = S.prec
    r0 = min([float(x['r0']) for x in N]); r3 = min([float(x['r3']) for x in N])
    if not all(le(a, b) or le(c, b) for a, b, c in zip(T, j['T'], res['T'])): bad.append('T')
    if not (le(w, j['w']) or le(res['w'], j['w'])): bad.append('w2')
    for p, own, st in (('r0', res['r0'], r0), ('r3', res['r3'], r3)):
        if not le(own, st): bad.append(p)
        if not le(own, j[p]): bad.append(p + ' (slab record)')
        info[p] = [float(own), st, st / float(own)]
    if not all(x['r0'] >= j['r0'] and x['r3'] >= j['r3'] for x in N): bad.append('link N.r >= slab r')
    info['low'] = res['low']; info['nodes'] = res['nodes']
    ms = S.means(Q); d = 9e9
    for q in range(Q):
        lo, hi = ballends(j['Lsub'][q])
        if not (le(A(lo), ms[q]) and le(ms[q], A(hi))): bad.append(f'mean {q}')
        b = arith(N[q], j['T'], fr(j['h']) / Q)
        if b: bad.append([q, b])
        if q + 1 < Q and not (N[q]['A1'] <= N[q + 1]['A0'] and N[q]['Q1'] <= N[q + 1]['Q0']): bad.append(f'jump inside {q}')

def slab(R, k, LD, mod=None, res=None):
    t0 = time.time(); bad = []; info = {}; j, js, zb = load(R, k)
    if j['i'] != k: bad.append('index')
    if sha(zb) != j['sha256']: bad.append('sha256')
    if j['prev_sha256'] != sha(rd(f'{R}/init.json' if k == 0 else f'{R}/s_{k-1:05d}.json')): bad.append('prev_sha256')
    pr, CI = centre(zb); del zb
    if mod: j, pr, CI = mod(j, pr, CI)
    if len(CI) != j['K'] + 1 or len(CI[0]) != j['M'] or pr != j['prec']: bad.append('shape')
    s0, h = fr(j['s0']), fr(j['h'])
    if not h > 0: bad.append('h')
    S = Slab(CI, pr, h); del CI
    if res is None: res = S.sup_res()
    numbers(j, S, res, bad, info); ctx.prec = 520; a, _ = Slab.ends(S)
    if k == 0:
        beta, e = beta_e(R); d = sub(th0(LD, beta), a); info['start'] = [float(nmS(d, 0)), float(nmS(d, 5))]
        if s0 != 0: bad.append('t0')
        if not le(nmS(d, 0) + 2 * A(e), j['N'][0]['A0']): bad.append('start0')
        if not le(nmS(d, 5) + 64 * A(e), j['N'][0]['Q0']): bad.append('start5')
    else:
        p, _, zp = load(R, k - 1); ctx.prec = 520; pp, CP = centre(zp); P = Slab(CP, pp, fr(p['h'])); del CP; ctx.prec = 520; _, b = P.ends(); d = sub(b, a); info['jump'] = [float(nmS(d, 0)), float(nmS(d, 5))]
        if s0 != fr(p['s0']) + fr(p['h']): bad.append('time')
        if not le(arb(p['N'][-1]['A1']) + nmS(d, 0), j['N'][0]['A0']): bad.append('jump0')
        if not le(arb(p['N'][-1]['Q1']) + nmS(d, 5), j['N'][0]['Q0']): bad.append('jump5')
    return dict(i=k, ok=not bad, bad=bad, json_sha=js, code=CODE, Q=int(j['Q']), M=j['M'], K=j['K'], **info, t=round(time.time() - t0, 1), rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024), res

def closure(LD, beta, N=32768):
    """[cert] closureInt beta and the slope integral.  Integrands f(alpha) = cos(alpha+th0), sin(alpha+th0) sin 2alpha are 2pi-periodic (up to nothing) and even,
    so I0 f = (1/2) int over a period.  Shifted trapezoid rule alpha_j = (j+1/2) 2pi/N (other nodes than gam0.py / check_p1data.py); f analytic in the strip |Im| <= a,
    |f| <= cosh(a + sum |c_n| sinh(n a)) (times cosh 2a), error of the period integral <= 4 pi sup|f| / (e^{aN}-1)."""
    ctx.prec = 640; v = th0(LD, beta); X = [acb(0)] * N; z = arb.pi() / N
    for n, c in enumerate(v, 1): X[n] = acb(0, 1) * c * acb(0, -z * n).exp()          # Re( i c e^{-i n alpha} ) = c sin(n alpha)
    y = acb.dft(X); C = Z = arb(0)
    for i in range(N):
        al = (2 * i + 1) * z; s, c = (al + F(y[i].real)).sin_cos(); C += c; Z += s * (2 * al).sin()
    a = arb(1) / 80; G = (a + sum((abs(c) * (n * a).sinh() for n, c in enumerate(v, 1)), arb(0))).cosh(); E = up(2 * arb.pi() * G * (2 * a).cosh() / ((a * N).exp() - 1)); r = arb(0, 1) * E
    return F(C * z + r), F(Z * z + r)

def final(R, LD, n):
    bad = []; info = {}; beta, e = beta_e(R)
    if not LD['b2_lo_q'] <= beta <= LD['b2_hi_q']: bad.append('beta_mem')
    C, Z = closure(LD, beta); info['closureInt'] = C.str(8); info['slope'] = Z.str(15)
    if not le(abs(C), A(e)): bad.append('close')
    if not le(A(Fr(3, 2)), Z): bad.append('slope')
    ctx.prec = 300; sig = Fr(0); hi = lo = arb(0); pc = 0
    for k in range(n):
        j, _, _ = load(R, k); Q = int(j['Q']); h = fr(j['h']); sig += h; w = arb(j['w'])
        for q in range(Q):
            N = j['N'][q]; pc += 1; Y, A1 = arb(N['Lam']), arb(N['A1']); dm = Y ** 2 * A1 * (2 * w + Y ** 2 * A1) / arb.pi(); l, u = ballends(j['Lsub'][q])
            hi += A(u) + dm * A(h / Q); lo += A(l) - dm * A(h / Q)
    info.update(pieces=pc, sigma=str(sig)); a, b = A(LD['L0_q']) * (-F(hi)).exp(), A(LD['L0_q']) * (-F(lo)).exp()
    if sig != LD['sigma96_q']: bad.append('tn')
    if not le(A(LD['L96_lo_q']), a): bad.append('len_lo')
    if not le(b, A(LD['L96_hi_q'])): bad.append('len_hi')
    wd = A(LD['L96_hi_q'] - LD['L96_lo_q']); info['len_room'] = [float((a - A(LD['L96_lo_q'])) / wd), float((A(LD['L96_hi_q']) - b) / wd)]
    j, js, zb = load(R, n - 1); pr, CI = centre(zb); S = Slab(CI, pr, fr(j['h'])); ctx.prec = 400; _, en = S.ends(); m = [arb(0)] * max(x[0] for x in LD['m96'])
    for i, a_, x in LD['m96']: m[i - 1] = m[i - 1] + dyv(a_, x)
    d = sub(en, m); tot = [up(sum((abs(x) * i ** p for i, x in enumerate(d, 1)), arb(0)) + arb(j['N'][-1]['s'][p])) for p in range(5)]   # sup over all real x, |sin|,|cos| <= 1
    if not all(le(x, A(y)) for x, y in zip(tot, LD['e96'])): bad.append('last')
    info['last_room'] = [float(A(y) / x) for x, y in zip(tot, LD['e96'])]
    if json.loads(rd(f'{R}/final.json'))['prev_sha256'] != js: bad.append('final hash')
    return dict(final=True, ok=not bad, bad=bad, code=CODE, **info)

if __name__ == '__main__':
    R, O = sys.argv[1:3]; os.makedirs(O, exist_ok=True); LD = lean(); f = f'{O}/fields.jsonl'; n = 0
    while os.path.exists(f'{R}/s_{n:05d}.json'): n += 1
    have = {}
    if os.path.exists(f):
        for l in open(f):
            r = json.loads(l)
            if r['code'] == CODE and r['ok']: have[r['i']] = r['json_sha']
    order = list(range(n - 1, -1, -1))
    for k in order:
        if have.get(k) == sha(rd(f'{R}/s_{k:05d}.json')): continue
        try: r, _ = slab(R, k, LD)
        except (ArithmeticError, ValueError, KeyError, TypeError, IndexError, zlib.error) as e: r = dict(i=k, ok=False, bad=[repr(e)], code=CODE, json_sha='', Q=0)
        open(f, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True)
        if r['ok']: have[k] = r['json_sha']
    fi = final(R, LD, n); s = dict(all_ok=fi['ok'] and sorted(have) == list(range(n)) and all(have[k] == sha(rd(f'{R}/s_{k:05d}.json')) for k in have), slabs=n, passed=len(have), final=fi, code=CODE)
    json.dump(s, open(f'{O}/summary.json', 'w'), indent=1); print(json.dumps(s))
