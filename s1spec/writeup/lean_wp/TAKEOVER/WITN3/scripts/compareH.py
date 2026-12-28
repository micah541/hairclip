"""token comparison of round 4: (1) hairclip_blowup_finiteFG / finiteFH: only hP2 differs; (2) CertForG / CertForH, TipG / TipH, LamG / LamH.   (functions from ../../WITN2/scripts/compare2.py)"""
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../WITN2/scripts/compare2.py'), encoding='utf-8').read().split('T = dict(')[0]; full = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../WITN2/scripts/compare2.py'), encoding='utf-8').read()
exec(src); exec(full[full.index('def st('):full.index('A, B = ')])
a, b = [tok(th(rd(f), n)) for f, n in (('P2W5/Combined.lean', 'hairclip_blowup_finiteFG'), ('P2W6/Combined.lean', 'hairclip_blowup_finiteFH'))]
print('finiteFG -> finiteFH differences:', [(x, y) for x, y in zip(a, b) if x != y], 'same length', len(a) == len(b), 'tokens', len(a), 'conclusion identical', a[a.index('(hSigns'):] == b[b.index('(hSigns'):])
for (f, n), (g, m) in ((('P2W5/CertG.lean', 'CertForG'), ('P2W6/CertH.lean', 'CertForH')), (('P2W5/TipG.lean', 'TipG'), ('P2W6/TipH.lean', 'TipH')), (('P2W5/TipG.lean', 'LamG'), ('P2W6/TipH.lean', 'LamH'))):
    A, B = st(rd(f), n), st(rd(g), m); print(n, len(A), '->', m, len(B), '; dropped', [k for k in A if k not in B], 'new', [k for k in B if k not in A], 'changed', [(k, [(x, y) for x, y in zip(A[k].split() if isinstance(A[k], str) else A[k], B[k].split() if isinstance(B[k], str) else B[k]) if x != y][:4]) for k in B if k in A and A[k] != B[k]])
