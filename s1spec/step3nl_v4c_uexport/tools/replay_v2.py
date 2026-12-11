#!/usr/bin/env python3
"""u_export replay v2: the exact (fmpq) Prop. U closure from the EXPORTED LITERALS ONLY (no gate rerun, no B&B), Lean shape.

  cd tools && PYTHONHASHSEED=0 python3 wd.py 800 ../logs/replay_v2_runN.log -- python3 -B replay_v2.py --inp ../out/u_export.json --out ../out/replay_v2.json

Checks (kill criterion = any FAIL):
  (i)   every exported field: certified enclosure (arb_ball) and raw double on the right side of the literal;
  (ii)  derived literals re-derived by closed arithmetic: K_jk = Kraw_jk + exact fold of the Kz fields, c223, c33, Z1R >= b1 + pU1;
  (iii) sweeps: closed sums from the exported lists (ln r <= (r - 1/r)/2) reproduce the export's per-y_c values;
  (iv)  Phi_j by closed arithmetic from the forcing fields (witness square roots);
  (v)   closure: (K2) at the late centre and the 18 present cells, U-fine vs Lean BhFine, (R2), (R<2), theta(28), b-absorber, (K3) windows,
        M1z, level-2 budget reserve (merged Young), exactly in fmpq with rational square-root witnesses (u_exact).
Reads the export JSON, the Lean files of repo HEAD 8043db9 (blob hashes asserted), and the frozen u_exact/u_sweeps/common."""
import os, sys, json, argparse, subprocess, hashlib
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'base')); sys.path.insert(1, HERE)
def _sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()
FROZEN = {'base/common.py': 'fea8cf80ea07b098ad45b42dadd75cb440dd53a4db61b72e13374be37609d13c', 'u_sweeps.py': '0b7f53e0bf5419c010c6e56d500d168cfd4c2d977da115f597ec9083c95ae093',
          'u_exact.py': '5de89d72c205977f5a7de8ed36c76e21b1c3a26a8d4660f29b763592f5d8e8da'}
for f_, h_ in FROZEN.items(): assert _sha(os.path.join(HERE, f_)) == h_, f_
ap = argparse.ArgumentParser(); ap.add_argument('--inp', required=True); ap.add_argument('--out', required=True); A_ = ap.parse_args()
from flint import arb, fmpq, ctx
from common import Q, A, upf, lof
import u_sweeps as SW
import u_exact as UX
ctx.prec = 200
E = json.load(open(A_.inp)); INSHA = _sha(A_.inp)
REPO = '/mnt/c/Users/micahw/hairclip'
def git(*a): return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True, check=True).stdout.strip()
HEAD = git('rev-parse', 'HEAD'); assert HEAD == E['repo']['head'], HEAD
for rel, blob in E['repo']['blobs'].items():
    assert git('rev-parse', 'HEAD:' + rel) == blob and git('hash-object', REPO + '/' + rel) == blob, rel
LC = E['lean_constants']
LEANC = dict(Eh=[Q(x) for x in LC['Eh']], Bh=[Q(x) for x in LC['Bh']], C0=[Q(x) for x in LC['C0']], C1=[Q(x) for x in LC['C1']], BhFine=[Q(x) for x in LC['BhFine']],
             abar=Q(LC['abar']), betabar=Q(LC['betabar']), g=Q(LC['g']), H2=[Q(x) for x in LC['H2']], H3=[Q(x) for x in LC['H3']])
FL = E['fields']; L = {nm: Q(f['lit']) for nm, f in FL.items()}
ROWS = []
def row(id_, what, ok, val=None, lit=None, note=''):
    ROWS.append(dict(id=id_, what=what, status='PASS' if ok else 'FAIL', value=None if val is None else float(val), literal=None if lit is None else float(lit),
                     room=(float(lit / val) if (val is not None and lit is not None and val > 0) else None), note=note))

# (i) fields
nf = 0
for nm, f in FL.items():
    q = L[nm]; enc = arb(f['arb_ball']); raw = Q(f['raw']) if isinstance(f['raw'], str) else Q(repr(f['raw']))
    # literal on the right side of the certified ball and of raw; raw = the export's tightest double, consistent with the printed
    # ball to within one double ulp (the decimal print of the ball is wider than the internal ball by ~1e-20 relative)
    ulp = Q(1, 2 ** 52)
    if f['dir'] == 'up': ok = bool(arb(enc.upper()) <= A(q)) and raw <= q and bool(arb(enc.upper()) <= A(raw * (1 + ulp)))
    else: ok = bool(arb(enc.lower()) >= A(q)) and raw >= q and bool(arb(enc.lower()) >= A(raw * (1 - ulp)))
    nf += 1
    if not ok: row('FIELD.' + nm, 'enclosure/raw on the right side of the literal', False)
row('FIELDS', '%d exported fields: enclosure and raw double on the right side of the literal (dir up: upper <= lit, raw <= lit, upper <= raw (1 + 2^-52))' % nf, all(r['status'] == 'PASS' for r in ROWS))

# (ii) derived literals
SUPLq = {0: Q(11, 100), 1: Q(267, 500)}
Kq = {j: {} for j in range(3)}; CUB = {}
for nm in FL:
    if nm.startswith('Kraw_'): Kq[int(nm[5])][int(nm[6])] = L[nm]
for fo in E['notes']['K_fold']:
    j = fo['level']; key = fo['cls']; nm = 'Kz_%d_%s' % (j, ''.join(str(x) for x in key)); w = L[nm]
    for x in fo['sups']: w = w * SUPLq[x]
    if isinstance(fo['into'], str):
        kk = tuple(int(c) for c in fo['into'].strip('cubic()').replace(' ', '').split(',')); CUB[kk] = CUB.get(kk, fmpq(0)) + w
    else:
        a_, b_ = fo['into']
        if a_ == b_: Kq[j][a_] = Kq[j].get(a_, fmpq(0)) + w
        else: Kq[j][a_] = Kq[j].get(a_, fmpq(0)) + w / 2; Kq[j][b_] = Kq[j].get(b_, fmpq(0)) + w / 2
nkz = sum(1 for nm in FL if nm.startswith('Kz_')); assert nkz == len(E['notes']['K_fold']), (nkz, len(E['notes']['K_fold']))
for j in range(3):
    for k, val in Kq[j].items():
        row('K_%d%d' % (j, k), 'K_%d%d = Kraw + folded Kz (exact) <= literal' % (j, k), val <= L['K_%d%d' % (j, k)], val, L['K_%d%d' % (j, k)])
row('c223', 'c223 = (2,2,3) class (exact) <= literal', CUB.get((2, 2, 3), fmpq(0)) <= L['c223'], CUB.get((2, 2, 3), fmpq(0)), L['c223'])
c33v = L['W33'] * L['C_eta'] / 3 + CUB.get((2, 2, 2), fmpq(0)); row('c33', 'c33 = W33 C_eta/3 + (2,2,2) class (exact) <= literal', c33v <= L['c33'], c33v, L['c33'])
Z = E['zone3_pad']; b1 = Q(Z['box'][1]); Z1R = Q(Z['Z1R'])
row('Z1R', 'b1 + pU1(379.5) <= Z1R (b1 = %s, Z1R = %s)' % (Z['box'][1], Z['Z1R']), b1 + L['pU1_3795'] <= Z1R, b1 + L['pU1_3795'], Z1R)
row('Z1R.M1', 'Z1R <= M_1 = 0.52', Z1R <= Q('0.52'), Z1R, Q('0.52'))
row('Z1box', 'b0 <= 0.15, bz <= 0.16', Q(Z['box'][0]) <= Q('0.15') and Q(Z['box'][2]) <= Q('0.16'))

# (iii) sweeps
S = E['sweeps']; Gd = [Q(x) for x in S['grid']]; vq = {k: [Q(x) for x in vv] for k, vv in S['G'].items()}; Tq = {k: Q(x) for k, x in S['T'].items()}
for k in Tq: assert Tq[k] == L['ST_%s' % k]
assert all(Gd[i] < Gd[i + 1] for i in range(len(Gd) - 1)) and Gd[0] == 56 and len(Gd) - 1 == S['n_intervals']
for k in vq: assert len(vq[k]) == len(Gd) - 1 and all(x >= 0 for x in vq[k])
cm_q = Q(1, 4) - LEANC['abar']
SWE = SW.sweep_values(Gd, vq, Tq, cm_q)
swd = {str(yc).replace('/', 'o'): dict(Sigma_in=d['inn'], Sigma_E=d['E'], Sigma_X=d['X'], Sigma_rs2=d['rs'], S_X=d['S_X']) for yc, d in SWE.items()}
okp = all(swd[a][k] <= Q(x) and Q(x) <= swd[a][k] * (1 + Q(1, 10 ** 14)) for a, d in S['per_yc_closed'].items() for k, x in d.items())
row('SWEEPS', 'closed sums from the exported lists (%d intervals x 4 + 4 tails) reproduce the export per-y_c values (to 1e-14, outward)' % S['n_intervals'], okp)
row('SWEEP.Ghat22', 'f_rs uses the exported Ghat_22 literal', Q(S['Ghat22_in_rs']) == L['Ghat_22'])

# (iv) Phi
ABAR = LEANC['abar']; UMAX = Q(9, 100)
def Phi_exact(yc):
    t1 = ABAR * Q('1.0246') * UMAX / yc * UX.sq_up(L['D28phi28'] * L['int_W_em2s'])
    return [(t1 + L['cprime_%d' % j] * UMAX * L['exp_0p6'] * UX.sq_up(L['D28phi28']) / (4 * Q(28 ** 4)) * (Q(28) / yc) ** 2) / cm_q for j in range(3)]
PHI = {str(yc).replace('/', 'o'): Phi_exact(yc) for yc in SW.YC_LIST}

# (v) closure
F = dict(Gam1=L['Gamma1_Theta'], D28p=L['D28phi28'], phi28=L['phi28'], ell_lo=L['ell1_lo'], L_max=L['L_max'], Lmax=L['L_max'], R=L['R_ratio'], c33=L['c33'], c223=L['c223'],
         GH=[[L['Ghat_%d%d' % (j, k)] for k in range(j + 1)] for j in range(3)], K={j: {k: L['K_%d%d' % (j, k)] for k in Kq[j]} for j in range(3)},
         footw=[fmpq(0), L['footw_1'], L['footw_2']], outer=[L['outer_%d' % j] for j in range(3)], CAD=L['CA_D'], qD=L['qD'],
         Din=[L['Delta_in_%d' % j] for j in range(3)], deltaU=[L['deltaU_%d' % j] for j in range(3)], U1at={'84': L['U1_84']})
cells = []
for c in E['cells']:
    cells.append(dict(name=c['name'], sw=c['sw'], c2=L['c2_' + c['name']], c3=L['c3_' + c['name']], ufine=c['ufine'], zoneI_II=c['zoneI_II'], b=Q(c['b'])))
    if c['zoneI_II']: F['U1at'][c['name']] = L['U1_' + c['name']]
UX.NODES.clear()
RC = UX.closure(F, LEANC, cells, swd, PHI, 'replay_v2', record=True)
UX.K3(F, LEANC, RC['out'], cells, 'replay_v2')
BUD = E['notes']['budget']
for j in range(3):
    b = BUD[str(j)]; ntop = sum(b['columns'].values()); e_ = Q(b['eps'])
    used = Q(3, 2) + ntop * Q(2, 25) * (1 - e_) + Q(b['reserve'])
    UX.node('replay_v2|level-%d budget used (3/2 + %d x (2/25)(1-%s) + %s) <= 2' % (j, ntop, b['eps'], b['reserve']), used, Q(2))
    if j == 2: UX.node('replay_v2|level-2 budget reserve 2 - used >= 1/25', 2 - used, Q(1, 25), d='lo')
for j in range(3):
    UX.node('replay_v2|late centre B_%d <= Bhat_%d' % (j, j), RC['out']['late'][0][j], LEANC['Bh'][j])
fails = [r['id'] for r in ROWS if r['status'] == 'FAIL'] + [n['name'] for n in UX.NODES if n.get('ok') is False]
OUT = dict(what='u_export replay v2: exact Prop. U closure from the exported literals only', input=dict(path=os.path.abspath(A_.inp), sha256=INSHA),
           rows=ROWS, nodes=UX.NODES, min_slack=float(RC['worst'][0]), at=[RC['worst'][1], RC['worst'][2]], ufine=[float(x) for x in RC['ufine']],
           ufine_room=[float(LEANC['BhFine'][j] / RC['ufine'][j]) for j in range(3)], late_slack=[float(RC['slack'][('late', j)]) for j in range(3)],
           babs=float(RC['babs']), kill=dict(failures=fails, verdict='PASS' if not fails else 'KILL'),
           args=dict(argv=sys.argv, python=sys.version.split()[0], flint=__import__('flint').__version__, prec=ctx.prec, head=HEAD,
                     env={k: os.environ.get(k) for k in ('PYTHONHASHSEED',)}, frozen=FROZEN))
tmp = A_.out + '.tmp'; json.dump(OUT, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, A_.out)
print('replay_v2: min slack %.10f at %s; ufine rooms %s; late %s; verdict %s %s' % (OUT['min_slack'], OUT['at'], OUT['ufine_room'], OUT['late_slack'], OUT['kill']['verdict'], fails[:10]))
