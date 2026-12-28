"""token comparison: (1) hairclip_blowup_finite / finiteN / finiteM (statement: only the premise hP2 differs); (2) clauses of CertForN / CertForM."""
import re, os
L = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../../../lean/CWFlow/Hairclip')) + '/'
rd = lambda f: open(L + f, encoding='utf-8').read(); tok = lambda s: re.sub(r'/-.*?-/', ' ', re.sub(r'--[^\n]*', '', s), flags=re.S).split()
th = lambda s, n: re.search(r'theorem ' + n + r'\s(.*?):=\s', s, re.S).group(1)
T = dict(finite=('Main/Final.lean', 'hairclip_blowup_finite'), finiteN=('P2W/Main.lean', 'hairclip_blowup_finiteN'), finiteM=('P2W2/Main.lean', 'hairclip_blowup_finiteM')); T = {k: tok(th(rd(f), n)) for k, (f, n) in T.items()}
for q in ('finite', 'finiteN'): a, b = T[q], T['finiteM']; i = a.index('(hSigns'); j = b.index('(hSigns'); print(q, '-> finiteM differences:', [(x, y) for x, y in zip(a, b) if x != y], 'same length', len(a) == len(b), 'conclusion identical', a[i:] == b[j:])
def st(s, n):
    m = re.search(r'structure ' + n + r'\b.*?: Prop where\n(.*?)(?=\n(?:/--|theorem|def|end|structure|section|variable|/-!|@\[|lemma|namespace)|\Z)', s, re.S); out = {}; s = re.sub(r'/-.*?-/', '', m.group(1), flags=re.S)
    for x in re.finditer(r"^  (\S+(?: \S+)*?) :(?!=)(.*?)(?=^  \S+(?: \S+)*? :(?!=)|\Z)", s, re.S | re.M):
        for k in x.group(1).split(): out[k] = ' '.join(x.group(2).split())
    return out
A, B = st(rd('P2W/CertN.lean'), 'CertForN'), st(rd('P2W2/CertM.lean'), 'CertForM')
print('CertForN -> CertForM: dropped', [k for k in A if k not in B], 'new', [k for k in B if k not in A], 'changed', [(k, A[k][:300], B[k][:300]) for k in B if k in A and re.sub(r'P2A\.|P2W\.', '', A[k]) != re.sub(r'P2A\.|P2W\.', '', B[k])])
