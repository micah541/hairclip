"""negative tests of check_run.py on slab 57 (and slab 0, final block)"""
import sys, os, copy; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_run as Q; from check_run import *
R = sys.argv[1]; LD = lean(); K0 = 57; bad = 0
def say(name, got, want):
    global bad
    ok = (not got) == (want == 'accept') and (want in ('accept', 'any') or any(want in str(x) for x in got)); bad += not ok; print('OK ' if ok else 'BAD', name, '->', str(got)[:200], flush=True)
def run(name, f, want, recompute=True):
    def mod(j, pr, CI): j = copy.deepcopy(j); r = f(j, CI); return (j, pr, CI) if r is None else (j, pr + r, CI)
    try: r, _ = slab(R, K0, LD, mod, None if recompute else RES); say(name, r['bad'], want); return r
    except (ArithmeticError, ValueError, TypeError) as e: say(name, [repr(e)], want)
r, RES = slab(R, K0, LD); say('control', r['bad'], 'accept'); r0 = r['r0'][1]; j, _, zb = load(R, K0); pr, CI0 = centre(zb); h = fr(j['h'])
# residual at the three times s = -1, 0, 1 only
def three(CI):
    S = Slab(CI, pr, h); T, D = cheb_nodes(S.K, 2, [0, 1, 2]); U = arb_mat(T) * S.Cm; V = arb_mat(D) * S.Cm; o = []
    for i in range(3): x, _ = rho([U[i, n] for n in range(S.M)], [V[i, n] * A(2 / h) for n in range(S.M)]); o.append((float(nmS(x, 0)), float(nmS(x, 3))))
    return [max(z) for z in zip(*o)]
n = 5; amp = r0 * float(h) * 30; dl = int(amp * 2.0 ** pr)
def hidden(j, CI):          # + dl s^2 (1-s^2)^2 * 32 sin(5x): value and time derivative vanish at s = -1, 0, 1
    for k, a in ((0, 2), (2, -1), (4, -2), (6, 1)): CI[k][n - 1] += a * dl
C1 = copy.deepcopy(CI0); hidden(None, C1); print('   residuals at s=-1,0,1: original', three(CI0), 'with hidden error', three(C1), 'stored r0, r3', r['r0'][1], r['r3'][1])
run('error of the centre hidden from the three times s=-1,0,1', hidden, 'r0')
run('one coefficient C[20][300] + 2^20 ulp', lambda j, CI: CI[20].__setitem__(299, CI[20][299] + 2 ** 60), 'any')
run('top modes n > 0.6 M set to 0', lambda j, CI: [row.__setitem__(slice(int(.6 * len(row)), None), [0] * (len(row) - int(.6 * len(row)))) for row in CI] and None, 'r')
run('h * (1+2^-40)', lambda j, CI: j.__setitem__('h', [str(int(j['h'][0]) * 2 ** 40 + int(j['h'][0])), j['h'][1] - 40]), 'r0')
def sc(key, x): return lambda j, CI: ([N.__setitem__(key, N[key] * x) for N in j['N']], j.__setitem__(key, j[key] * x))[0] and None
run('r0 * 0.39', sc('r0', .39), 'r0', False); run('r3 * 0.39', sc('r3', .39), 'r3', False)
run('N[7].r3 below the slab value', lambda j, CI: j['N'][7].__setitem__('r3', j['r3'] * .999), 'link', False)
run('r0 NaN', lambda j, CI: j['N'][3].__setitem__('r0', float('nan')), 'any', False)
run('A1 of piece 9 * (1-1e-3), next A0 too', lambda j, CI: (j['N'][9].__setitem__('A1', j['N'][9]['A1'] * .999), j['N'][10].__setitem__('A0', j['N'][9]['A1']))[0], 'growth', False)
run('s4 * (1-2e-4)', lambda j, CI: j['N'][5]['s'].__setitem__(4, j['N'][5]['s'][4] * (1 - 2e-4)), 'box', False)
run('T1 * 0.9', lambda j, CI: j['T'].__setitem__(1, j['T'][1] * .9), 'T', False)
run('T shifted by one index', lambda j, CI: j.__setitem__('T', [j['T'][1]] + j['T'][:1] + j['T'][2:]), 'T', False)
run('w * 0.9', lambda j, CI: j.__setitem__('w', j['w'] * .9), 'w2', False)
run('Lsub of piece 4 replaced by that of piece 5', lambda j, CI: j['Lsub'].__setitem__(4, j['Lsub'][5]), 'mean', False)
run('A0 of piece 11 below A1 of piece 10', lambda j, CI: j['N'][11].__setitem__('A0', j['N'][10]['A1'] * (1 - 1e-15)), 'jump', False)
run('first A0 without the joint', lambda j, CI: j['N'][0].__setitem__('A0', json.loads(rd(f'{R}/s_{K0-1:05d}.json'))['N'][-1]['A1'] * .9999999), 'jump0', False)
run('scale 2^-pr changed', lambda j, CI: 1, 'any')
S = Slab(CI0, pr, h); S.Cm[3, 4] = arb('nan')
try: S.sup_res(); say('NaN coefficient', [], 'any')
except ArithmeticError as e: say('NaN coefficient', [repr(e)], 'any')
nn = 69; f = lambda LD: final(R, LD, nn)['bad']; say('final control', f(LD), 'accept')
def L2(**k): d = dict(LD); d.update(k); return d
say('e96_4 / 500', f(L2(e96=LD['e96'][:4] + [LD['e96'][4] / 500])), 'last')
m = list(LD['m96']); m[1] = (m[1][0], m[1][1] + (1 << 80), m[1][2]); say('modes96: b_2 + 2^-44', f(L2(m96=m)), 'last')
w = LD['L96_hi_q'] - LD['L96_lo_q']; say('L96_lo + 60% of the box', f(L2(L96_lo_q=LD['L96_lo_q'] + w * Fr(3, 5))), 'len_lo'); say('L96_hi - 60%', f(L2(L96_hi_q=LD['L96_hi_q'] - w * Fr(3, 5))), 'len_hi')
say('sigma96 + 2^-77', f(L2(sigma96_q=LD['sigma96_q'] + Fr(1, 2 ** 77))), 'tn')
g = list(LD['g']); g[0] = (g[0][0], g[0][1] + 1, g[0][2]); say('Gamma0 mode 1 + 1 ulp', f(L2(g=g)), 'close')
be = Q.beta_e; Q.beta_e = lambda R: (be(R)[0] + Fr(1, 10 ** 123), be(R)[1]); say('beta + 1e-123', f(LD), 'close'); Q.beta_e = be
print('BAD tests:', bad)
