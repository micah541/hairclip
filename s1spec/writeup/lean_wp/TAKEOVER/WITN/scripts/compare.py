"""token comparison: (1) hairclip_blowup_finite / finiteN; (2) every clause of the *F structures and CertForN / the originals (only listed clauses missing)."""
import re, os
L = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../../../lean/CWFlow/Hairclip')) + '/'
rd = lambda f: open(L + f, encoding='utf-8').read(); tok = lambda s: re.sub(r'/-.*?-/', ' ', re.sub(r'--[^\n]*', '', s), flags=re.S).split()
th = lambda s, n: re.search(r'theorem ' + n + r'\s(.*?):=\s', s, re.S).group(1)
a, b = tok(th(rd('Main/Final.lean'), 'hairclip_blowup_finite')), tok(th(rd('P2W/Main.lean'), 'hairclip_blowup_finiteN'))
print('theorem differences:', [(x, y) for x, y in zip(a, b) if x != y], len(a) == len(b))
N = rd('P2W/CertN.lean')
def st(s, n):
    m = re.search(r'structure ' + n + r'\b.*?: Prop where\n(.*?)(?=\n(?:/--|theorem|def|end|structure|section|variable|/-!|@\[|lemma|namespace)|\Z)', s, re.S); out = {}; s = re.sub(r'/-.*?-/', '', m.group(1), flags=re.S)
    for x in re.finditer(r"^  (\S+(?: \S+)*?) :(?!=)(.*?)(?=^  \S+(?: \S+)*? :(?!=)|\Z)", s, re.S | re.M):
        for k in x.group(1).split(): out[k] = ' '.join(x.group(2).split())
    return out
files = [os.path.join(d, f) for d in ('P2', 'P2A', 'P2T') for f in os.listdir(L + d) if f.endswith('.lean')]
src = {f: rd(f) for f in files}
def norm(s):
    s = re.sub(r'\bksE J\.W th l\b', 'ks', re.sub(r'\bUE J (rW|r) th l\b', 'U', s)); s = s.replace('(ks)', 'ks').replace('(U)', 'U'); s = re.sub(r'P2\.|P2T\.|Main\.|S1Ex\.', '', s); return s
for o, n in (('Zone0', 'Zone0F'), ('Cert0N', 'Cert0F'), ('Cert4', 'Cert4F'), ('FrameNum', 'FrameNumF'), ('TipCert', 'TipCertF'), ('RayCert', 'RayCertF'), ('NormNum', 'NormNumF'), ('SlabCertN', 'SlabCertF'), ('CertFor', 'CertForN'), ('SupCert', None)):
    A = [st(s, o) for s in src.values() if re.search(r'structure ' + o + r'\b.*?: Prop where', s, re.S)]
    if n is None: print(o, 'fields', list(A[0])); continue
    A = A[0]; B = st(N, n); print(o, '->', n, len(A), len(B), 'dropped', [k for k in A if k not in B], 'new', [k for k in B if k not in A], 'changed', [k for k in B if k in A and norm(A[k]) != norm(B[k])])
    for k in B:
        if k in A and norm(A[k]) != norm(B[k]): print('   ', k, '\n      old', A[k][:420], '\n      new', B[k][:420])
