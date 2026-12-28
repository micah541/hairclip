"""[cert] c4l.py for `P2W.BaseCertN` (witness-free premise): the source of ../../P2CERT/scripts/c4l.py with the replacements listed in REP (each must match exactly once), then executed.
 1 constants from L/P2A/BaseCert.lean (leanconst.py), not typed;
 2 zone: U_a >= max(Uc_a(x), Uc_a(2l-x) + 2 (|k_a| + slk_a/l^(a+1))/kapm Lambda_b), slk = (.0011, 2.5, 7000) (`UE`, `ksE` of P2W/Major.lean);
 3 clause `slack` for the same l on both sides: 2 U_j l1^j <= (.0022, 5, 14000) with the UPPER end l1 of l (c4l used l0);
 4 c1.py forms H0, H1, H2, e2 with the upper end of l, kapm = 18.9/l1 uses the printed upper end (9 digits, <= 1e-8 larger): factor 1 + 1e-8;
 5 `the` from out/the.json (direct range on every slab).
Input: ../P2CERT/out as c4l.py, and out/the.json.   usage: c4n.py OUTFILE [--A4 q] [--slk q] (negative tests: A4, or slk, multiplied by q)"""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(H, '../../P2CERT/scripts')); sys.path[:0] = [H, P]
import json, leanconst as LC
A = sys.argv[1:]; SLK = '1'
if '--slk' in A: k = A.index('--slk'); SLK = A[k + 1]; A = A[:k] + A[k + 2:]
A[0] = os.path.abspath(A[0]); THE = json.load(open(os.path.join(H, '../out/the.json')))
REP = [
 ("A0, A4, W, de, Kp = Q('1.1e-12'), Q('1.4e-6') * (qs(NEG) if NEG else 1), Q('5e-5'), Q('3.5e-14'), Q(10)", "A0, A4, W, de, Kp = LC.C['nA0'], LC.C['nA4'] * (qs(NEG) if NEG else 1), LC.C['nW'], LC.C['nde'], LC.Kp; SLKQ = [Q(11, 10000) * Q(SLK), Q(5, 2) * Q(SLK), Q(7000) * Q(SLK)]"),
 ("al, be, PHI = Q(8, 100), Q(5, 100), Q('4.12e-26');", "al, be, PHI = LC.C['nα'], LC.C['nβ'], LC.C['nΦ'];"),
 ("Cc, PHI4, eta4 = Q(48 * 10 ** 9), Q('7e-15'), Q(1, 10)", "Cc, PHI4, eta4 = LC.C['nCc'], LC.C['nΦ4'], Q(1, 10)"),
 ("nY0, nD0, nD4 = Q('1.0302e-24'), Q('1e-27'), Q('2e-15')", "nY0, nD0, nD4 = LC.C['nY0'], LC.C['nD0'], LC.C['nD4']"),
 ("NF = [Q('1.1e-12'), Q('4.14564e-11'), Q('1.48725e-9'), Q('4.96702e-8'), Q('1.5e-6')]", "NF = LC.nF"),
 ("LMAXF, XMF, XBF = Q('6.49201905343e-5'), Q(370100), Q(377000)", "LMAXF, XMF, XBF = LC.C['lmaxF'], LC.C['XmF'], LC.XB"),
 ("LMAXF * (q0_1 + R_tip) <= Q('6.75e-5')", "LMAXF * (q0_1 + R_tip) <= LC.lam4"),
 ("(l1 <= Q(371000))", "(l1 <= LC.size_l)"),
 ("nm = {k: qs(v) for k, v in d['norms'].items()};", "nm = {k: qs(v) * (Q(100000001, 100000000) if k in ('H0', 'H1', 'H2', 'e2') else 1) for k, v in d['norms'].items()};"),
 ("for a_ in (1, 2): u.append((look(UT[a_], ylo, yhi) + 2 * (kb(a_, sw) + look(UT[a_ + 1], ylo - win, yhi + win)) / ar(km) * Lbr).upper())",
  "for a_ in (1, 2): u.append(fmax([look(UT[a_], r0 * f0, r1 * f1), (look(UT[a_], ylo, yhi) + 2 * (kb(a_, sw) + ar(SLKQ[a_]) / L0 ** (a_ + 1)) / ar(km) * Lbr).upper()]))"),
 ("sl_ = [(2 * look(UT[j], .1 * f0 - win, .98 * f1 + win) * L0 ** j).upper() for j in (1, 2, 3)]", "sl_ = [(2 * look(UT[j], .1 * f0 - win, .98 * f1 + win) * L1 ** j).upper() for j in (1, 2, 3)]"),
 ("ok['slack'] = all(bool(v <= arb(b)) for v, b in zip(sl_, ('.0022', '5', '14000')))", "ok['slack'] = all(bool(v <= 2 * ar(b)) for v, b in zip(sl_, SLKQ)) and all(b <= c for b, c in zip(SLKQ, (Q(11, 10000), Q(5, 2), Q(7000))))"),
 ("ok_the = bool(the_sup_bd <= ar(de))", "the_sup_bd = fmax(arb(r['sup']) for r in THE['rows']); ok_the = THE['all'] and [r['slab'] for r in THE['rows']] == list(range(2, 181)) and bool(the_sup_bd <= ar(de))"),
 ("cert='BaseCert: ", "cert='BaseCertN (witness-free): "),
]
src = open(os.path.join(P, 'c4l.py'), encoding='utf-8').read()
for a, b in REP: assert src.count(a) == 1, (src.count(a), a); src = src.replace(a, b)
sys.argv = [os.path.join(P, 'c4l.py')] + A; __file__ = sys.argv[0]
exec(compile(src, 'c4n(c4l)', 'exec'))
