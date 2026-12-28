"""token comparison: (1) hairclip_blowup_finite / finiteM / finiteD (statement: only the premise hP2 differs); (2) clauses of CertForM / CertForD.   (functions from ../../WITN2/scripts/compare2.py)"""
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../WITN2/scripts/compare2.py'), encoding='utf-8').read().split('T = dict(')[0]; full = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../WITN2/scripts/compare2.py'), encoding='utf-8').read()
exec(src); exec(full[full.index('def st('):full.index('A, B = ')])
T = {k: tok(th(rd(f), n)) for k, (f, n) in dict(finite=('Main/Final.lean', 'hairclip_blowup_finite'), finiteM=('P2W2/Main.lean', 'hairclip_blowup_finiteM'), finiteD=('P2W3/Main.lean', 'hairclip_blowup_finiteD')).items()}
for q in ('finite', 'finiteM'):
    a, b = T[q], T['finiteD']; i = a.index('(hSigns'); j = b.index('(hSigns'); print(q, '-> finiteD differences:', [(x, y) for x, y in zip(a, b) if x != y], 'same length', len(a) == len(b), 'conclusion identical', a[i:] == b[j:])
A, B = st(rd('P2W2/CertM.lean'), 'CertForM'), st(rd('P2W3/CertD.lean'), 'CertForD')
print('CertForM', len(A), 'clauses, CertForD', len(B), '; dropped', [k for k in A if k not in B], 'new', [k for k in B if k not in A], 'changed', [k for k in B if k in A and A[k] != B[k]])
