"""The constants of L/P2A/BaseCert.lean as exact rationals (no typed copies).  `C` : name -> Fraction;  `nF` : list."""
import re, os
from fractions import Fraction as Q
L = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../../../lean/CWFlow/Hairclip')) + '/'
TXT = open(L + 'P2A/BaseCert.lean', encoding='utf-8').read()
def val(s):
    s = s.strip(); m = re.fullmatch(r'(\d+) / 2 \^ (\d+)', s)
    if m: return Q(int(m[1]), 2 ** int(m[2]))
    m = re.fullmatch(r'(\d+) / (\d+)', s); return Q(int(m[1]), int(m[2])) if m else Q(s)
C = {m[1]: val(m[2]) for m in re.finditer(r'^def (\w+) : ℝ := (.+)$', TXT, re.M)}
nF = [val(x) for x in re.search(r'def nF : ℕ → ℝ\n((?:  \| .*\n)+)', TXT)[1].replace('\n', '|').split('|') if '=>' in x for x in [x.split('=>')[1]]]
XB = Q(int(re.search(r'def bFin .*?baseOf \(D 180\) U dg (\d+)', TXT)[1]))
def fld(rx): return val(re.search(rx, TXT)[1])
Kp = fld(r'eK : C\.K\' = (\S+)'); clock = fld(r'blam D i τ \^ 4 ≤ (\S+)'); size_l = fld(r'bl D i τ ≤ (\d+)'); lam4 = fld(r'lmaxF \* \(q₀ 1 \+ R\) ≤ (\S+)')
assert len(C) == 16 and len(nF) == 5, (sorted(C), nF)
if __name__ == '__main__':
    for k, v in sorted(C.items()): print(k, v)
    print('nF', nF, 'XB', XB, 'Kp', Kp, 'clock', clock, 'size_l', size_l, 'lam4', lam4)
