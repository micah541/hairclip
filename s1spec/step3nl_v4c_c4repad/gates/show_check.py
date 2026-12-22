"""every `show ...` line of final/ModM/Arith.lean = the ModArith fact of the same name with the literals of final/{ModM,E02S,EIS}/Const text substituted (token for token), hence true by arith_recheck."""
import re, sys
R = '/home/claude/s1spec/step3nl_v4c_c4repad'; base = sys.argv[1] if len(sys.argv) > 1 else R + '/final'; LE = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
def inst(p, n):
    s = open(p, encoding='utf-8').read().replace('\r\n', '\n'); s = s[s.index('def ' + n):]; d = {}
    for m in re.finditer(r'^  (\w+) := (\S+)', s, re.M): d.setdefault(m.group(1), m.group(2))
    return d
E = {'C': inst(base + '/ModM/Const.lean', 'modC'), 'C2': inst(base + '/E02S/Const.lean', 'e02C'), 'CE': inst(LE + '/EIS/Const.lean', 'eiC')}
s = open(base + '/ModM/Arith.lean', encoding='utf-8').read().replace('\r\n', '\n'); facts = {}
for sm in re.finditer(r'^structure ModArith(\d+) .*? where\n(.*?)(?=^\S)', s, re.M | re.S):
    for m in re.finditer(r'^  (\w+) : (.*)$', sm.group(2), re.M): assert m.group(1) not in facts; facts[m.group(1)] = m.group(2)
from fractions import Fraction
norm = lambda t: re.sub(r'\d+(?:\.\d+)?(?:e-?\d+)?', lambda q: str(Fraction(q.group(0))), re.sub(r'[\s()]', '', t).replace(':ℝ', ''))   # numerals compared by value
n = bad = 0; seen = set()
for m in re.finditer(r'^  (\w+) := by\n    show (.*?)\n    norm_num', s, re.M | re.S):
    f, t = m.group(1), m.group(2); w = re.sub(r'\b(C2|CE|C)\.(\w+)', lambda q: '(' + E[q.group(1)][q.group(2)] + ')', facts[f]); n += 1; seen.add(f)
    if norm(w) != norm(t): bad += 1; print('MISMATCH', f, norm(w)[:200], '|', norm(t)[:200]) if bad < 6 else None
print('facts', len(facts), 'show lines', n, 'mismatch', bad, 'facts without show', len(set(facts) - seen))
