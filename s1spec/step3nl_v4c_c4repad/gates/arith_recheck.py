"""RM1 review tool: independent exact-rational evaluation of every field of `ModArith` (snapshot Arith.lean) at the
literals `modC` (snapshot Const.lean), `eiC` (EIS/Const.lean), `e02C` (E02S/Const.lean).  Own parser (no code shared
with UNITM_S1/tools or UNITM_G0/tools); python stdlib only.  Prints failures and the rooms of the tight nodes.
usage: nice -n 19 python3 -I -B arith_recheck.py"""
import re, json, sys, hashlib
from fractions import Fraction as Fr
SNAP = '/home/claude/s1spec/step3nl_v4c_c4repad/shadow/ModM/'
LEAN = '/home/claude/s1spec/step3nl_v4c_c4repad/shadow/'
def block(path, start):
    s = open(path, encoding='utf-8').read().replace('\r\n', '\n')
    b = s[s.index(start):]
    d = {}
    for m in re.finditer(r'^\s+(\w+) := (-?[0-9][0-9.eE+-]*)\s*(?:--.*)?$', b, re.M):
        if m.group(1) not in d: d[m.group(1)] = Fr(m.group(2))
    return d
C = block(SNAP + 'Const.lean', 'def modC'); CE = block(LEAN + 'EIS/Const.lean', 'def eiC'); C2 = block(LEAN + 'E02S/Const.lean', 'def e02C')
ENV = {'C': C, 'CE': CE, 'C2': C2}
TOK = re.compile(r'\s*(?:(C2|CE|C)\.(\w+)|([0-9]+(?:\.[0-9]+)?(?:[eE][-+]?[0-9]+)?)|(≤|<|\^|[-+*/()]))')
def tokens(s):
    out = []; i = 0; s = s.rstrip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise ValueError('tok ' + s[i:i + 40])
        i = m.end()
        if m.group(1): out.append(('v', ENV[m.group(1)][m.group(2)]))
        elif m.group(3): out.append(('v', Fr(m.group(3))))
        else: out.append(('o', m.group(4)))
    return out
class P:
    def __init__(s, t): s.t = t; s.i = 0
    def pk(s): return s.t[s.i] if s.i < len(s.t) else (None, None)
    def nx(s): x = s.t[s.i]; s.i += 1; return x
    def expr(s):   # + - (left assoc); unary minus binds looser than * (Lean: -a * b = -(a*b)), same value anyway
        neg = False
        if s.pk() == ('o', '-'): s.nx(); neg = True
        v = s.term()
        if neg: v = -v
        while s.pk() in (('o', '+'), ('o', '-')):
            op = s.nx()[1]; w = s.term(); v = v + w if op == '+' else v - w
        return v
    def term(s):
        v = s.pow()
        while s.pk() in (('o', '*'), ('o', '/')):
            op = s.nx()[1]; w = s.pow(); v = v * w if op == '*' else v / w
        return v
    def pow(s):
        v = s.atom()
        if s.pk() == ('o', '^'):
            s.nx(); e = s.atom(); assert e.denominator == 1; v = v ** int(e)
        return v
    def atom(s):
        k, x = s.nx()
        if k == 'v': return x
        if x == '(':
            v = s.expr(); assert s.nx() == ('o', ')'); return v
        if x == '-': return -s.atom()
        raise ValueError(x)
src = open(SNAP + 'Arith.lean', encoding='utf-8').read().replace('\r\n', '\n')
facts = []
for sm in re.finditer(r'^structure ModArith(\d+) .*? where\n(.*?)(?=^\S)', src, re.M | re.S):
    for line in sm.group(2).split('\n'):
        m = re.match(r'^  (\w+) : (.*)$', line)
        if m: facts.append((m.group(1), m.group(2)))
bad = []; rooms = {}
for name, body in facts:
    t = tokens(body)
    rel = [i for i, x in enumerate(t) if x in (('o', '≤'), ('o', '<'))]
    assert len(rel) == 1, (name, body)
    a = P(t[:rel[0]]); b = P(t[rel[0] + 1:]); av = a.expr(); bv = b.expr()
    assert a.i == len(a.t) and b.i == len(b.t), name
    ok = av < bv if t[rel[0]][1] == '<' else av <= bv
    if not ok: bad.append(name)
    rooms[name] = float((bv - av) / abs(bv)) if bv != 0 else None
print('fields modC', len(C), 'eiC', len(CE), 'e02C', len(C2), 'facts', len(facts), 'failures', bad)
tight = ['qbl_ub', 'SFabal_ub', 'SFbal_ub', 'FNEED_ub', 'NEEDE_ub', 'qjoint0_copositive', 'qjoint1_copositive', 'qjoint2_copositive',
         'QB_copositive', 'QAB_ub', 'DAB_ub', 'HOB_ub', 'CAB0_ub', 'BETA0d_ub', 'PI3T_ub', 'LOOPC_ub', 'H33_ub', 'OFFD_ub', 'nu_lt', 'fac_ub']
for n in tight:
    print(f'{n:22s}', rooms.get(n), [b for nm, b in facts if nm == n][0][:150] if n in rooms else 'ABSENT')
json.dump(dict(nfacts=len(facts), failures=bad, rooms={n: rooms.get(n) for n in tight},
               sha=dict(Arith=hashlib.sha256(open(SNAP + 'Arith.lean', 'rb').read()).hexdigest(), Const=hashlib.sha256(open(SNAP + 'Const.lean', 'rb').read()).hexdigest())),
          open('/home/claude/s1spec/step3nl_v4c_c4repad/out/gates/arith_recheck.json', 'w'), indent=1)
print('smallest nontrivial rooms (>1e-13):', sorted(((v, k) for k, v in rooms.items() if v and v > 1e-13))[:14])
