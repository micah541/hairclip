"""(a) every changed literal keeps its sign (all sign facts `0 <= C.x`, `0 < C.x` survive); (b) lists every `norm_num [..e02C|modC..]`, `decide`, rfl use outside ModM/Arith whose
statement line is not a pure sign fact, for hand gating; (c) cells_literals (ModM/Bridges.lean:28)."""
import re, json, glob, os
from fractions import Fraction as F
SH = '/home/claude/s1spec/step3nl_v4c_c4repad/shadow/'
def inst(p, n):
    s = open(p, encoding='utf-8').read().replace('\r\n', '\n'); s = s[s.index('def ' + n):]; d = {}
    for m in re.finditer(r'^  (\w+) := ([-+0-9.eE]+)', s, re.M): d.setdefault(m.group(1), F(m.group(2)))
    return d
R = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; ok = True; chg = {}
for f, n in (('ModM/Const.lean', 'modC'), ('E02S/Const.lean', 'e02C'), ('EIS/Const.lean', 'eiC')):
    a, b = inst(R + f, n), inst(SH + f, n); assert a.keys() == b.keys(); c = [k for k in a if a[k] != b[k]]; chg[n] = c
    s = all((a[k] > 0) == (b[k] > 0) and (a[k] < 0) == (b[k] < 0) for k in a); ok &= s; print(n, 'fields', len(a), 'changed', len(c), 'signs kept', s)
E, M = inst(SH + 'EIS/Const.lean', 'eiC'), inst(SH + 'ModM/Const.lean', 'modC')
t = open(SH + 'Cells/Table.lean', encoding='utf-8').read(); t = t[t.index('namespace AEq'):]; A = {}
for m in re.finditer(r'^def (\w+) : ℚ := ([-+0-9.eE]+)\s*$', t, re.M): A.setdefault(m.group(1), F(m.group(2)))
L = [E['BETA0'] + E['BETA0_dlead'] <= A['beta0lead'] + A['beta0dlead'], E['BETA1'] <= A['beta1'], E['BETAF'] <= A['betaF'], E['QB'] <= A['qb'], M['qblSup'] == A['qblSup'], M['stripBR2'] == A['strip'], E['FN0'] <= A['fn0'], E['FN1'] <= A['fn1'], E['C3'] <= A['fn2']]
print('cells_literals', L); ok &= all(L)
al = set(chg['modC']) | set(chg['e02C'])
for f in sorted(glob.glob(SH + '**/*.lean', recursive=True)):
    r = os.path.relpath(f, SH)
    if r in ('ModM/Arith.lean', 'ModM/Const.lean', 'E02S/Const.lean', 'ModM/E0Num.lean', 'ModM/Chain.lean'): continue
    for i, l in enumerate(open(f, encoding='utf-8'), 1):
        fl = [x for x in re.findall(r'(?:e02C|modC|modArith_hair)\.(\w+)', l) if x in al]
        if fl and not re.search(r'0 [≤<] (\(?(e02C|modC|1 \+)|modC)', l): print('  USE', r, i, l.strip()[:170])
print('OK' if ok else 'FAIL')
