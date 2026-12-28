"""token comparison: (1) hairclip_blowup_finite / finiteM / finiteG (statement: only the premise hP2 differs); (2) clauses of CertForM / CertForD.   (functions from ../../WITN2/scripts/compare2.py)"""
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../WITN2/scripts/compare2.py'), encoding='utf-8').read().split('T = dict(')[0]; full = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../WITN2/scripts/compare2.py'), encoding='utf-8').read()
exec(src); exec(full[full.index('def st('):full.index('A, B = ')])
T = {k: tok(th(rd(f), n)) for k, (f, n) in dict(finite=('Main/Final.lean', 'hairclip_blowup_finite'), finiteM=('P2W2/Main.lean', 'hairclip_blowup_finiteM'), finiteG=('P2W5/Main.lean', 'hairclip_blowup_finiteG')).items()}
for q in ('finite', 'finiteM'):
    a, b = T[q], T['finiteG']; i = a.index('(hSigns'); j = b.index('(hSigns'); print(q, '-> finiteG differences:', [(x, y) for x, y in zip(a, b) if x != y], 'same length', len(a) == len(b), 'conclusion identical', a[i:] == b[j:])
A, B = st(rd('P2W4/CertE.lean'), 'CertForE'), st(rd('P2W5/CertG.lean'), 'CertForG')
print('CertForE', len(A), 'clauses, CertForG', len(B), '; dropped', [k for k in A if k not in B], 'new', [k for k in B if k not in A], 'changed', [k for k in B if k in A and A[k] != B[k]])
for (f, n), (g, m) in ((('P2W3/Cyl.lean', 'CylD'), ('P2W5/EndG.lean', 'CylG')), (('P2W3/Ray.lean', 'RayD'), ('P2W5/EndG.lean', 'RayG')), (('P2W4/TipE.lean', 'TipE'), ('P2W5/TipG.lean', 'TipG')), (('P2W4/TipE.lean', 'TipCellE'), ('P2W5/TipG.lean', 'TipCellG')), (('P2W4/TipE.lean', 'RowE'), ('P2W5/TipG.lean', 'RowG')), (('P2W4/TipE.lean', 'LamE'), ('P2W5/TipG.lean', 'LamG'))):
    A, B = st(rd(f), n), st(rd(g), m); print(n, len(A), '->', m, len(B), '; dropped', [k for k in A if k not in B], 'new', [k for k in B if k not in A], 'changed', [k for k in B if k in A and A[k] != B[k]])
a, b = tok(th(rd('P1F/Main.lean'), 'hairclip_blowup_finiteFS')), tok(th(rd('P2W5/Combined.lean'), 'hairclip_blowup_finiteFG')); print('finiteFS -> finiteFG differences:', [(x, y) for x, y in zip(a, b) if x != y], 'same length', len(a) == len(b))
