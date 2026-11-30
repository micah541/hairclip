#!/usr/bin/env python3
"""step3nl_v4c_outer2_addendum (tag v4c_outer2_add, 28 Nov 2026): certified addendum for the level-2 outer-annulus constants
kappa^o_{2k} of Lemma S(A) (R5'), route ROUTE_OUT2 §2 (option 1, approved by Micah).

Promoted from writeup/lean_wp/R_OUT2/tools/out2_cert.py (mode 'rec'; same class enumeration, same chain cells/tables).
Finding (D1_L2 fork D3, ROUTE_OUT2 §1): fix13_v37chain/t2_A/rigor/outer_L2.py:100 builds the IBP'd outer class weights with
c0 = A(v*mult*co), dropping the Leibniz factor of eps = e^{-4s} (ramp_rep.py:132 has c0 = A(v*mult*4**p*co)); and
outer_L2.py:210 evaluates T5 as sup[theta_*^2/(4 delta' a_o Theta)] + sup[|theta_*''|/2] instead of the stated
sup[theta_*^2/(4 delta' a_o Theta) + |theta_*''|/2] (Lemma 'tools on O', outer_L2.py docstring l.16).

This stage (read-only on the chain; imports its modules, writes only into this directory):
  (R) regression: level_classes as coded (no 4**p), the chain's own parameters (from outer_L2.json) -> must reproduce the
      pinned outer_L2.json level-2 kappa (|rel| <= 1e-12);
  (C) certificate: 4**p restored (the identity is tools: R_OUT2/tools/leib_check.py, sympy), free parameters
      mu02 = 131/20, mu12 = 463/100 (T2 mixed pairs (0,2), (1,2)), delta_(2,4) = 423/10000 (T3), chain mu = 131/1000,
      delta_T5 = 93/10^7, T5 as ONE sup of the combined function cell by cell; reserve used <= delta_o = 1/4 asserted;
      every new kappa_2k <= pinned outer_L2.json kappa_2k AND <= SAlit kap2k (SA/Consts.lean) asserted.
  (I) information only: (C) with T5 as the sum of the two sups (shows the combined sup is needed).
arb prec 200, outward (chain's Cells/tenc: ball upper ends; parameters exact rationals).
Output: out/outer2_addendum.json (no timing inside; timing on stderr).  Inputs hashed; those pinned in manifest_v38 asserted.
Run: cd /home/claude/s1spec/step3nl_v4c_outer2_addendum && (ulimit -v 800000; PYTHONHASHSEED=0 nice -n 19 python3 -B tools/outer2_addendum.py [--out PATH])"""
import sys, os, json, math, hashlib, platform, time, re, argparse
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
T0 = time.time()
HERE = '/home/claude/s1spec/step3nl_v4c_outer2_addendum'
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor'
MANI = '/home/claude/s1spec/step4/p2/out_v38/FINAL_manifest_v38.json'
CONSTS = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SA/Consts.lean'
LEIB = '/home/claude/s1spec/writeup/lean_wp/R_OUT2/tools/leib_check.py'
ROUTE = '/home/claude/s1spec/writeup/lean_wp/R_OUT2/ROUTE_OUT2.md'
REF_REC = '/home/claude/s1spec/writeup/lean_wp/R_OUT2/out/out2_rec_N1200.json'
ap = argparse.ArgumentParser(); ap.add_argument('--out', default=HERE + '/out/outer2_addendum.json'); ap.add_argument('--N', type=int, default=1200)
CLA = ap.parse_args(); OUTP = os.path.abspath(CLA.out); assert OUTP.startswith(HERE + '/out/'), 'writes only into out/'
N = CLA.N
sys.path.insert(0, C)
cwd = os.getcwd(); import arlib as L; import outer_L2 as OLM; import ramp_rep as RR; os.chdir(cwd)
from arlib import WX, A, Q_, arb
from flint import ctx
assert ctx.prec == 200
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def fu(x): return L.fup(x)
def rs(x): return x.str(25, radius=True)

def level_classes(j, T, At, with4p):
    """outer_L2.level_classes verbatim, except the eps-derivative factor 4**p when with4p (ramp_rep.py:132 form)."""
    n = j + 2; cls = {}
    for (a, b), mons in T[j].items():
        if (a, b) == (n, n): continue
        if j < 2 or b <= j: wts = [((a, b), 0, Q_(1))]; route = 'direct'
        elif a == b: wts = [((j, n), 0, Q_(1)), ((j, j), 2, Q_(1, 2))]; route = 'top'
        elif a == j: wts = [((j, j), 1, Q_(1, 2))]; route = '23'
        else: wts = [((a, j), 1, Q_(1)), ((a + 1, j), 0, Q_(1))]; route = 'T4'
        for (m, i, r), co in mons.items():
            if m == 0: continue
            if route == 'T4': assert m <= 1
            for pr, d, v in wts:
                for p, q, u, mult in RR.leib(d):
                    R = r + u; c0 = A(v*mult*(4**p if with4p else 1)*co); assert c0 >= 0
                    for X, val in At[(i, R)].items():
                        I, fac = OLM.fold(list(pr) + list(X))
                        ft = RR.top_jet(i, R, X) if sorted(I) == [2, 2, 3] and X == (3,) else None
                        cls.setdefault((I, ft), []).append(dict(c=c0*val*fac, c_nof=c0*fac, k=(m, q), i=i, R=R, X=X))
    return cls

WR = L.load(L.OUT + '/weights_t2.json'); PIN = L.load(L.OUT + '/outer_L2.json')
assert int(PIN['N']) == N, ('cells must be the chain cells', PIN['N'])
T = WX.build_tables(); At = L.at_eval(OLM.M0o, OLM.M1o, OLM.Uo)
a_o = (1 + A(OLM.M0o)**2)**-2; Z1 = OLM.Z1
assert a_o.overlaps(A(Q_(16, 25)))
FSUP = {'a1': (WX.sup_rat_arb('a', 1, OLM.M0o), WX.sup_rat_arb('a', 2, OLM.M0o)), 'b0': (WX.sup_rat_arb('b', 0, OLM.M0o), WX.sup_rat_arb('b', 1, OLM.M0o))}
D, DE, D3 = OLM.build(); Cc = OLM.Cells(N, D, DE, D3)
def supE(comps): return Cc.sup(lambda i: sum((c*Cc.B[i][k] for c, k in comps), arb(0))*Cc.eo[i])
def supEnv(comps):
    def f(i):
        tot = arb(0)
        for c, k in comps:
            b = Cc.BE[i][k]
            if b is None: return None
            tot += c*b
        return tot
    return Cc.sup(f)
def supW2Th(comps):
    def f(i):
        tot = arb(0)
        for c, k in comps:
            b = Cc.B3[i][k]
            if b is None: return None
            tot += c*b
        return (tot/Cc.aux[i]['p3'])**2*Cc.eo[i]
    return Cc.sup(f)
sup_e1 = Cc.sup(lambda i: Cc.aux[i]['e1']*Cc.eo[i]); sup_e2 = Cc.sup(lambda i: Cc.aux[i]['e2']*Cc.eo[i])
sup_thQ = Cc.sup(lambda i: Cc.aux[i]['thQ']*Cc.eo[i]); sup_th2 = Cc.sup(lambda i: Cc.aux[i]['th2']*Cc.eo[i]); sup_rho = Cc.sup(lambda i: Cc.aux[i]['rho']*Cc.eo[i])
LV = WR['levels']['2']; dlo = A(Q_(LV['O']['delta_o'])); Yo = LV['Ytilde']['plateau_O']
foot = LV['O']['outer_foot_N2']; res_foot = LV['O']['outer_foot_reserve']
assert dlo.overlaps(A(Q_(1, 4))) and dlo.rad() == 0
EXPECT = {(0, 2), (1, 2), (2, 2), (2, 4), (2, 3), (2, 2, 2), ((2, 2, 3), 'a1'), ((2, 2, 3), 'b0')}
def class_sups(with4p):
    cls = level_classes(2, T, At, with4p); S = {}
    for (I, ft), lst in cls.items():
        comps = [(e['c'], e['k']) for e in lst]
        if I in ((0, 2), (1, 2), (2, 2)): S[I] = supE(comps)
        elif I == (2, 4): S[I] = supW2Th(comps); assert S[I] is not None
        elif I in ((2, 3), (2, 2, 2)): S[I] = supEnv(comps); assert S[I] is not None
        elif I == (2, 2, 3):
            dc = []
            for e in lst:
                assert RR.top_jet(e['i'], e['R'], e['X']) == ft and ft in FSUP
                f, fp = FSUP[ft]; m, q = e['k']; assert m + q <= 2
                dc += [(e['c_nof']*f, (m, q + 1)), (e['c_nof']*f*4, (m, q)), (e['c_nof']*fp*A(OLM.M1o), (m, q))]
            S[(I, ft)] = supEnv(dc); assert S[(I, ft)] is not None
        else: raise SystemExit('unclosed class %s' % (I,))
    assert set(S) == EXPECT, S.keys()
    return S
TQ = [Cc.aux[i]['thQ']*Cc.eo[i] for i in range(N)]; TP = [Cc.aux[i]['th2']*Cc.eo[i] for i in range(N)]
def t5_sumsup(dlq): return sup_thQ/(4*dlq*a_o) + sup_th2/2
def t5_comb(dlq):
    best = arb(0)
    for i in range(N):
        v = (TQ[i]/(4*dlq*a_o) + TP[i]/2).upper()
        if v > best: best = v
    return arb(best)
def kappa(S, mu02, mu12, dl24, muq, dlq, t5):
    Kp = S[((2, 2, 3), 'a1')] + S[((2, 2, 3), 'b0')]
    chainA = S[(2, 3)] + 2*Z1*S[(2, 2, 2)] + 2*Z1*Kp/3
    fixed2 = S[(2, 2)] + Z1*S[(2, 2, 2)]*sup_e1 + Z1*Kp/3*sup_e1 + Yo*sup_rho + foot
    T5 = t5(dlq); chain = chainA*(muq/2*T5 + sup_e2/(2*muq)); T3 = S[(2, 4)]/(4*dl24*a_o)
    mixed = S[(0, 2)]/(2*mu02) + S[(1, 2)]/(2*mu12)
    kap = [S[(0, 2)]*mu02/2, S[(1, 2)]*mu12/2, fixed2 + mixed + T3 + chain]
    used = dl24 + chainA*muq*dlq/2 + res_foot
    return kap, dict(chainA=chainA, fixed2=fixed2, T5=T5, chain_cost=chain, T3_cost=T3, mixed_to_k2=mixed, reserve_used=used)

pin = [PIN['res']['2']['kappa'][k] for k in range(3)]
ctext = open(CONSTS, encoding='utf-8').read()
SAlit = {}
for k in range(3):
    mm = re.search(r'^def kap2%d : ℝ := ([0-9.eE+-]+)\s*$' % k, ctext, re.M); assert mm, k; SAlit[k] = Fr(mm.group(1))
assert [SAlit[k] for k in range(3)] == [Fr('6.23115865475e-9'), Fr('3.91448135496e-8'), Fr('1.24150809521e-5')], SAlit
SAa = [A(Q_(SAlit[k].numerator, SAlit[k].denominator)) for k in range(3)]
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); LOG.append(s); print(s, flush=True)

# ---------------- (R) regression: as coded
S0 = class_sups(False)
cl = {tuple(c['I']) if c['ft'] is None else (tuple(c['I']), c['ft']): c for c in PIN['res']['2']['classes']}
ch = PIN['res']['2']['chain']
mu02c = A(Q_(math.sqrt(5.0/0.1))).mid(); mu12c = A(Q_(math.sqrt(5.0/0.2))).mid()
assert cl[(0, 2)]['mu'].overlaps(mu02c) and cl[(1, 2)]['mu'].overlaps(mu12c)
kap0, info0 = kappa(S0, cl[(0, 2)]['mu'], cl[(1, 2)]['mu'], cl[(2, 4)]['delta'], ch['mu'], ch['delta_T5'], t5_sumsup)
REG = []
for k in range(3):
    rel = abs(fu(kap0[k])/fu(pin[k]) - 1); REG.append(dict(k=k, asis_upper=fu(kap0[k]), pinned_upper=fu(pin[k]), rel=rel, ok=rel <= 1e-12))
    say('(R) as coded kappa_2%d %.13e  pinned %.13e  |rel| %.2e %s' % (k, fu(kap0[k]), fu(pin[k]), rel, 'ok' if rel <= 1e-12 else 'FAIL'))
assert all(r['ok'] for r in REG), 'regression failed: as-coded recomputation does not reproduce outer_L2.json'

# ---------------- (C) certificate
S1 = class_sups(True)
PAR = dict(mu02=Fr(131, 20), mu12=Fr(463, 100), dl24=Fr(423, 10000), mu=Fr(131, 1000), dlT5=Fr(93, 10**7))
PA = {k: A(Q_(v.numerator, v.denominator)) for k, v in PAR.items()}
kap1, info1 = kappa(S1, PA['mu02'], PA['mu12'], PA['dl24'], PA['mu'], PA['dlT5'], t5_comb)
assert (info1['reserve_used'] - dlo).upper() <= 0, 'reserve exceeded'
CERT = []
for k in range(3):
    le_p = bool((kap1[k] - pin[k]).upper() <= 0); le_s = bool((kap1[k] - SAa[k]).upper() <= 0)
    CERT.append(dict(k=k, kappa_upper=fu(kap1[k]), kappa_ball=rs(kap1[k]), pinned_upper=fu(pin[k]), SAlit=str(SAlit[k]),
                     ratio_pinned_upper=fu(kap1[k]/pin[k]), ratio_SAlit_upper=fu(kap1[k]/SAa[k]), le_pinned=le_p, le_SAlit=le_s))
    say('(C) kappa_2%d <= %.11e  pinned %.11e  ratio %.9f  SAlit %s ratio %.9f  <=pinned %s <=SAlit %s' % (
        k, fu(kap1[k]), fu(pin[k]), fu(kap1[k]/pin[k]), SAlit[k], fu(kap1[k]/SAa[k]), le_p, le_s))
say('(C) reserve used %.9f of 1/4 (T3 %s, chain %.9f, outer foot %.9f)' % (fu(info1['reserve_used']), PAR['dl24'], fu(info1['chainA']*PA['mu']*PA['dlT5']/2), fu(res_foot)))
FAIL = [c['k'] for c in CERT if not (c['le_pinned'] and c['le_SAlit'])]
# ---------------- (I) information: T5 as sum of sups with the same parameters
kapI, infoI = kappa(S1, PA['mu02'], PA['mu12'], PA['dl24'], PA['mu'], PA['dlT5'], t5_sumsup)
say('(I) T5 as sum of sups: kappa_22 ratio to pinned %.6f (combined sup %.6f)' % (fu(kapI[2]/pin[2]), fu(kap1[2]/pin[2])))
# cross-check against the R_OUT2 review run (same code path, informative)
REF = json.load(open(REF_REC)); xref = [abs(fu(kap1[k])/REF['kappa_upper'][k] - 1) for k in range(3)]
say('cross-check vs R_OUT2 out2_rec_N1200.json: |rel| %s' % ['%.1e' % x for x in xref]); assert max(xref) <= 1e-12

# ---------------- records
def _pins():
    P = {}
    def walk(o):
        if isinstance(o, dict):
            if isinstance(o.get('path'), str) and isinstance(o.get('sha256'), str):
                p = o['path'] if o['path'].startswith('/') else '/home/claude/s1spec/step4/' + o['path']
                P.setdefault(os.path.normpath(p), set()).add(o['sha256'])
            for v in o.values(): walk(v)
        elif isinstance(o, list):
            for v in o: walk(v)
    walk(json.load(open(MANI))); return P
PINS = _pins()
INPUTS = [MANI, CONSTS, LEIB, ROUTE, REF_REC, L.OUT + '/weights_t2.json', L.OUT + '/outer_L2.json', os.path.abspath(__file__),
          L.BASE + '/rigor/tables_exact.pkl']
for mn, mo in sorted(sys.modules.items()):
    f = getattr(mo, '__file__', None)
    if f and (f.startswith('/home/claude/s1spec/') or f.startswith('/mnt/c/')) and os.path.abspath(f) not in INPUTS: INPUTS.append(os.path.abspath(f))
INPUTS = sorted(set(INPUTS)); inp = {}; pinned = {}; unpinned = []
for p in INPUTS:
    h = sha(p); inp[p] = h; ps = PINS.get(os.path.normpath(p))
    if ps: assert h in ps, ('input does not match its manifest_v38 pin', p, h, ps); pinned[p] = h
    else: unpinned.append(p)
say('inputs %d (pinned in manifest_v38 and matching: %d; unpinned: %d)' % (len(inp), len(pinned), len(unpinned)))
args = dict(argv=['tools/outer2_addendum.py'] + sys.argv[1:], python=sys.version.split()[0], platform=platform.platform(),
            env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE')}, flint=getattr(sys.modules['flint'], '__version__', '?'),
            prec=ctx.prec, inputs=inp)
def sdict(S): return {str(k): dict(upper=fu(v), ball=rs(v)) for k, v in sorted(S.items(), key=lambda kv: str(kv[0]))}
out = dict(what='step3nl_v4c_outer2_addendum (tag v4c_outer2_add): level-2 outer kappa^o_2k of Lemma S(A) recomputed with the eps-derivative '
                'factor 4**p (outer_L2.py:100 omission) and T5 as the sup of the sum (outer_L2.py:210), free parameters re-chosen; certified <= pinned and <= SAlit',
           labels='[cert] arb prec 200 outward on the chain cells (N=%d); parameters exact rationals' % N,
           regression_as_coded=REG, certificate=CERT, all_ok=not FAIL,
           params={k: str(v) for k, v in PAR.items()}, a_o='16/25', delta_o='1/4',
           parts={k: dict(upper=fu(v), ball=rs(v)) for k, v in info1.items()},
           T5_combined=dict(upper=fu(info1['T5']), ball=rs(info1['T5']), function='max over cells of upper[eps om thQ/(4 dlT5 a_o) + eps om th2/2] (outer_L2.Cells aux thQ, th2)'),
           info_T5_sum_of_sups=dict(kappa22_upper=fu(kapI[2]), ratio_pinned=fu(kapI[2]/pin[2]), T5=fu(infoI['T5'])),
           sups=dict(e1=fu(sup_e1), e2=fu(sup_e2), thetaQ=fu(sup_thQ), theta_pp=fu(sup_th2), rho=fu(sup_rho)),
           class_sups_with4p=sdict(S1), class_sups_as_coded=sdict(S0),
           pins=dict(manifest=MANI, manifest_sha256=sha(MANI), pinned=pinned, unpinned=unpinned), args=args, log=LOG)
tmp = OUTP + '.tmp'; json.dump(out, open(tmp, 'w'), indent=1, sort_keys=True); os.replace(tmp, OUTP)
import resource
print('maxrss MB %.0f  time %.0fs' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024, time.time() - T0), file=sys.stderr)
print('wrote', OUTP)
if FAIL: raise SystemExit('CERTIFICATE FAILS for kappa_2%s: STOP (do not change SAlit)' % FAIL)
