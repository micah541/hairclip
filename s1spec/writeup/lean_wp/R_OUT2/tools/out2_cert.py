#!/usr/bin/env python3
"""R_OUT2 (Fable, 28 Nov 2026): level-2 outer-annulus constants kappa^o_{2k} of Lemma S(A) (R5'), recomputed with the
eps-derivative factor 4**p restored in the Leibniz expansion of the integrated-by-parts outer coefficients
(chain fix13_v37chain/t2_A/rigor/outer_L2.py:100 has c0 = A(v*mult*co); ramp_rep.py:132 has 4**p).
Read-only on the chain (imports its modules; nothing written there).  arb, prec 200, outward (chain's own Cells / tenc).
Modes:
  asis      : level_classes as coded, chain parameters            -> must reproduce out/outer_L2.json kappa (regression)
  patched   : 4**p restored, chain parameter rule (as D1_L2 d3_est4p.py)
  reopt2    : as reopt, and T5 evaluated as the text states it (lemmaS_A_v44.tex Lemma 'tools on O', outer_L2.py docstring l.16):
              sup_t[theta_*^2/(4 delta' a_o Theta) + |theta_*''|/2] cell by cell, instead of the chain's sum of the two sups;
              kappa_20, kappa_21 fitted with relative room ROOM01 = 1e-6 below the pinned values.
  rec       : as reopt2 with round parameters mu02 = 131/20, mu12 = 463/100, delta_(2,4) = 423/10000, mu = 131/1000, delta_T5 = 9.3e-6
  reopt     : 4**p restored, free parameters re-chosen (all are free in Lemma T / R5'):
              mu of the T2 mixed pairs (0,2),(1,2) set so that kappa_20, kappa_21 <= pinned chain values;
              reserve shares, chain mu and delta_T5 optimised (floats) and then evaluated in arb; reserve sum asserted.
Usage: (ulimit -v 800000; nice -n 19 python3 -B tools/out2_cert.py MODE [N])"""
import sys, os, json, math
C = '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor'
HERE = os.path.dirname(os.path.abspath(__file__)); OUTD = os.path.join(os.path.dirname(HERE), 'out')
sys.path.insert(0, C); sys.dont_write_bytecode = True
cwd = os.getcwd(); import arlib as L; import outer_L2 as OLM; import ramp_rep as RR; os.chdir(cwd)
from arlib import WX, A, Q_, arb
mode = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
with4p = mode != 'asis'
fu = lambda x: L.fup(x)

def level_classes(j, T, At):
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
T = WX.build_tables(); At = L.at_eval(OLM.M0o, OLM.M1o, OLM.Uo)
a_o = (1 + A(OLM.M0o)**2)**-2; Z1 = OLM.Z1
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
j = 2; LV = WR['levels']['2']; dlo = A(Q_(LV['O']['delta_o'])); Yo = LV['Ytilde']['plateau_O']
foot = LV['O']['outer_foot_N2']; res_foot = LV['O']['outer_foot_reserve']
cls = level_classes(2, T, At); S = {}; 
for (I, ft), lst in cls.items():
    comps = [(e['c'], e['k']) for e in lst]
    if I in ((0, 2), (1, 2), (2, 2)): S[I] = supE(comps)
    elif I == (2, 4): S[I] = supW2Th(comps); assert S[I] is not None
    elif I == (2, 3): S[I] = supEnv(comps); assert S[I] is not None
    elif I == (2, 2, 2): S[I] = supEnv(comps); assert S[I] is not None
    elif I == (2, 2, 3):
        dc = []
        for e in lst:
            assert RR.top_jet(e['i'], e['R'], e['X']) == ft and ft in FSUP
            f, fp = FSUP[ft]; m, q = e['k']; assert m + q <= 2
            dc += [(e['c_nof']*f, (m, q + 1)), (e['c_nof']*f*4, (m, q)), (e['c_nof']*fp*A(OLM.M1o), (m, q))]
        S[(I, ft)] = supEnv(dc); assert S[(I, ft)] is not None
    else: raise SystemExit('unclosed class %s' % (I,))
assert set(S) == {(0, 2), (1, 2), (2, 2), (2, 4), (2, 3), (2, 2, 2), ((2, 2, 3), 'a1'), ((2, 2, 3), 'b0')}, S.keys()
Kp = S[((2, 2, 3), 'a1')] + S[((2, 2, 3), 'b0')]
chainA = S[(2, 3)] + 2*Z1*S[(2, 2, 2)] + 2*Z1*Kp/3
fixed2 = S[(2, 2)] + Z1*S[(2, 2, 2)]*sup_e1 + Z1*Kp/3*sup_e1 + Yo*sup_rho + foot
pin = [PIN['res']['2']['kappa'][k] for k in range(3)]
SAlit = [A(Q_('6.23115865475e-9')), A(Q_('3.91448135496e-8')), A(Q_('1.24150809521e-5'))]
budget = dlo - res_foot
TQ = [Cc.aux[i]['thQ']*Cc.eo[i] for i in range(N)]; TP = [Cc.aux[i]['th2']*Cc.eo[i] for i in range(N)]
def t5sup(dlq):
    if mode not in ('reopt2', 'rec'): return sup_thQ/(4*dlq*a_o) + sup_th2/2
    best = arb(0)
    for i in range(N):
        v = (TQ[i]/(4*dlq*a_o) + TP[i]/2).upper()
        if v > best: best = v
    return arb(best)
def chain_cost(muq, dlq): return chainA*(muq/2*t5sup(dlq) + sup_e2/(2*muq))
if mode == 'rec':        # recommended round parameters (all free in Lemma T / R5'); T5 as sup of the sum
    mu02, mu12, dl24, muq, dlq = A(Q_(131, 20)), A(Q_(463, 100)), A(Q_(423, 10000)), A(Q_(131, 1000)), A(Q_(93, 10**7))
elif mode in ('asis', 'patched'):
    ch = PIN['res']['2']['chain'] if mode == 'asis' else L.load('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d3_est_outer_patched.json')['res']['2']['chain']
    mu02 = A(Q_(math.sqrt(5.0/0.1))).mid(); mu12 = A(Q_(math.sqrt(5.0/0.2))).mid()
    cl = {tuple(c['I']): c for c in (PIN if mode == 'asis' else L.load('/home/claude/s1spec/writeup/lean_wp/D1_L2/out/d3_est_outer_patched.json'))['res']['2']['classes']}
    dl24 = cl[(2, 4)]['delta']; muq, dlq = ch['mu'], ch['delta_T5']
else:
    # mixed-pair mu: largest 12-digit rational with s*mu/2 <= pinned kappa (lower end)
    def mu_fit(s, target):
        m = Q_(math.floor(float((2*target/s).lower())*(1 - (1e-6 if mode == 'reopt2' else 1e-13))*10**13), 10**13); assert (s*A(m)/2 - target).upper() <= 0; return A(m)
    mu02 = mu_fit(S[(0, 2)], pin[0]); mu12 = mu_fit(S[(1, 2)], pin[1])
    # float optimisation of (dl24, mu, dl_T5) under dl24 + chainA*mu*dl/2 <= budget
    Bf = float(budget.lower())*(1 - 1e-9); Af = fu(chainA); ao = float(a_o.lower()); s24 = fu(S[(2, 4)])
    c1 = fu(sup_thQ)/(4*ao); c2 = fu(sup_th2)/2; se = fu(sup_e2)
    pts = sorted(set((fu(a), fu(b)) for a, b in zip(TQ, TP)), reverse=True); nd = []; bm = -1.0
    for a_, b_ in pts:                       # non-dominated cells (float pre-selection for the optimiser only)
        if b_ > bm: nd.append((a_, b_)); bm = b_
    def tot(x, lm):
        d24 = Bf*x; Dc = Bf*(1 - x); mu = math.exp(lm); dl = 2*Dc/(Af*mu)
        t5 = max(a_/(4*dl*ao) + b_/2 for a_, b_ in nd) if mode == 'reopt2' else c1/dl + c2
        return s24/(4*ao*d24) + Af*(mu/2*t5 + se/(2*mu))
    best = (1e9, None, None)
    xs = [k/2000 for k in range(1, 2000)]; lms = [k/200 for k in range(-1400, 1400)]
    for x in xs:
        # golden-free: coarse then fine over lm
        v, lm = min((tot(x, lm), lm) for lm in lms[::20])
        v, lm = min((tot(x, l2), l2) for l2 in [lm + k/2000 for k in range(-200, 201)])
        if v < best[0]: best = (v, x, lm)
    _, x, lm = best
    dl24 = A(Q_(math.floor(Bf*x*1e12), 10**12)); muq = A(Q_(math.exp(lm)).limit_denominator(10**9))
    dlq = A(Q_(math.floor(2*Bf*(1 - x)/(Af*float(muq.upper()))*(1 - 1e-9)*1e15), 10**15))
used = dl24 + chainA*muq*dlq/2 + res_foot
assert (used - dlo).upper() <= 0, 'reserve exceeded'
kap = [S[(0, 2)]*mu02/2, S[(1, 2)]*mu12/2,
       fixed2 + S[(0, 2)]/(2*mu02) + S[(1, 2)]/(2*mu12) + S[(2, 4)]/(4*dl24*a_o) + chain_cost(muq, dlq)]
print('mode', mode, 'N', N)
print('class sups:', {str(k): '%.10g' % fu(v) for k, v in S.items()})
print('chainA %.10g  fixed2 %.10g  T3 %.10g  chain %.10g  mixed->k2 %.6g' % (fu(chainA), fu(fixed2), fu(S[(2, 4)]/(4*dl24*a_o)), fu(chain_cost(muq, dlq)), fu(S[(0, 2)]/(2*mu02) + S[(1, 2)]/(2*mu12))))
print('params: mu02 %.12g mu12 %.12g dl24 %.12g mu %.12g dlT5 %.12g  reserve used %.9f of %s' % (fu(mu02), fu(mu12), fu(dl24), fu(muq), fu(dlq), fu(used), dlo))
for k in range(3):
    print('kappa_2%d <= %.11e   pinned %.11e  ratio %.9f   SAlit ratio %.9f   <=pinned: %s  <=SAlit: %s' % (k, fu(kap[k]), fu(pin[k]), fu(kap[k]/pin[k]), fu(kap[k]/SAlit[k]), (kap[k] - pin[k]).upper() <= 0, (kap[k] - SAlit[k]).upper() <= 0))
json.dump(dict(mode=mode, N=N, kappa_upper=[fu(x) for x in kap], pinned_upper=[fu(x) for x in pin], le_pinned=[bool((kap[k] - pin[k]).upper() <= 0) for k in range(3)],
               le_SAlit=[bool((kap[k] - SAlit[k]).upper() <= 0) for k in range(3)], sups={str(k): fu(v) for k, v in S.items()},
               params=dict(mu02=str(mu02), mu12=str(mu12), dl24=str(dl24), mu=str(muq), dlT5=str(dlq), reserve_used=fu(used)),
               inputs={p: L.sha(p) for p in [C + '/outer_L2.py', C + '/ramp_rep.py', C + '/arlib.py', L.OUT + '/weights_t2.json', L.OUT + '/outer_L2.json', os.path.abspath(__file__)]}),
          open(os.path.join(OUTD, 'out2_%s_N%d.json' % (mode, N)), 'w'), indent=1)
