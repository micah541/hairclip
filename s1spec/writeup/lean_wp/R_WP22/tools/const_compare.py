#!/usr/bin/env python3
"""R_WP22: compare the alpha-equation literals of Cells/Table.lean (AEq) with the same certificate numbers in EIS/Const.lean (eiC)
and E02S/Const.lean (exact Fractions).  A beta-bound proved with one literal set transfers to the other only if literal_src <= literal_dst."""
import re
from fractions import Fraction as F
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
t = open('/home/claude/s1spec/writeup/lean_wp/WP22S/snap_final/Table.lean', encoding='utf-8').read()
cells = {m.group(1): F(m.group(2)) for m in re.finditer(r'^def (\w+) : ℚ := (-?[\d.]+(?:e-?\d+)?)\s*$', t.split('namespace A15')[0], re.M)}
def grab(path):
    s = open(path, encoding='utf-8').read(); out = {}
    for m in re.finditer(r'^\s+(\w+) := (-?[\d.]+(?:e-?\d+)?)\b', s, re.M): out.setdefault(m.group(1), F(m.group(2)))
    return out
eis = grab(H + 'EIS/Const.lean'); e02 = grab(H + 'E02S/Const.lean')
pairs = [('beta0lead', 'BETA0'), ('beta0dlead', 'BETA0_dlead'), ('beta1', 'BETA1'), ('betaF', 'BETAF'), ('fn0', 'FN0'), ('fn1', 'FN1'), ('fn2', 'C3'), ('qb', 'QB')]
print('%-11s %-12s %-26s %-26s %s' % ('Cells', 'EIS', 'Cells literal', 'EIS literal', 'EIS<=Cells (EIS-form bound => Cells-form)'))
for a, b in pairs:
    print('%-11s %-12s %-26s %-26s %s   rel diff %.2e' % (a, b, float(cells[a]).__repr__(), float(eis[b]).__repr__() if b in eis else None, (eis[b] <= cells[a]) if b in eis else None, float(cells[a] / eis[b] - 1) if b in eis else 0))
print('strip (STRIP_BETA_R2) Cells =', float(cells['strip']), '; EIS has no constant-strip field:', [k for k in eis if 'STRIP' in k.upper()][:6])
sf = [eis[k] for k in ('SF_beta_0', 'SF_beta_1', 'SF_beta_2')]
print('EIS U-3 form at S0=sI1=sI2=0.02, al=5e-4, supv2=0: ', float((sf[0] + eis['SF_beta_al'] * F('5e-4') + sf[1] + sf[2]) * F('0.02')), ' -> max supv2 for BTs <= STRIP_BETA_R2:',
      float((cells['strip'] - (sf[0] + eis['SF_beta_al'] * F('5e-4') + sf[1] + sf[2]) * F('0.02')) / eis['SF_beta_3']))
print('lamt: Cells lamtRes =', cells['lamtRes'], '\n      E02S LAMTabs =', e02.get('LAMTabs'), ' -> lamtRes + LAMTabs =', float(cells['lamtRes'] + e02['LAMTabs']), '(nonzero: two different "exact" reals)')
print('      E02S -LAMTabs <= -lamtAbs:', -e02['LAMTabs'] <= -cells['lamtAbs'])
