"""Generate per-term lemmas for stage1 of GraphOpKssStages.lean (removes maxHeartbeats raise).
usage: python3 split_stage1.py <orig.lean> <out.lean>"""
import ast, re, sys, sympy as sp
src = open(sys.argv[1], encoding='utf-8').read()
ATOMS = [('iteratedDeriv 4 u y','U4'),('iteratedDeriv 3 u y','U3'),('iteratedDeriv 2 u y','U2'),('deriv u y','U1'),
         ('gJi S u y','JI'),('gA S u y','A'),('S.k y','K'),('S.m y','M'),('S.p y','P'),('S.q y','Q'),('u y','U0')]
LEAN = {v:'('+k+')' for k,v in ATOMS}
HYP = {'K':'hK','M':'hM','P':'hP','Q':'hQ','U0':'hU0','U1':'hU1','U2':'hU2','U3':'hU3','A':'hA','JI':'hJi'}
def sub(s):
    for k,v in ATOMS: s = s.replace(k, v)
    return s
def unsub(s):
    for k,v in ATOMS: s = re.sub(r'\b'+v+r'\b', k, s)
    return s
m = re.search(r'def kap1s \(S : Shrinker\) \(u : ℝ → ℝ\) : ℝ → ℝ := fun y =>\n  (.*)\n', src)
body = m.group(1)
sb = sub(body)
tree = ast.parse(sb, mode='eval').body
leaves = []
def walk(n):
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add): walk(n.left); walk(n.right)
    else: leaves.append(n)
walk(tree)
assert len(leaves) == 16, len(leaves)
S = {v: sp.Symbol(v) for _,v in ATOMS}
K,M,P,Q,A,JI = (S[x] for x in ['K','M','P','Q','A','JI'])
D = {'K':M,'M':P/4,'P':-K*Q,'Q':1+K*P,'U0':S['U1'],'U1':S['U2'],'U2':S['U3'],'U3':S['U4'],
     'A':-(M*S['U0'])-K*S['U1']}
D['JI'] = -(JI**3)*(A*D['A'] + S['U1']*S['U2'])
def factors(n):
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult): return factors(n.left)+factors(n.right)
    assert isinstance(n, ast.Name), ast.dump(n); return [n.id]
def tolean(expr):
    expr = sp.expand(expr); out = []
    for mon, c in sp.Poly(expr, *[S[v] for _,v in ATOMS]).terms():
        c = sp.Rational(c)
        fs = []
        for (k,v),e in zip(ATOMS, mon):
            if e == 1: fs.append(LEAN[v])
            elif e > 1: fs.append(f'{LEAN[v]} ^ {e}')
        cs = f'({abs(c.p)} : ℝ)' if c.q == 1 else f'(({abs(c.p)} : ℝ) / {c.q})'
        t = ' * '.join([cs]+fs)
        out.append(('- ' if c < 0 else '+ ') + t)
    s = ' '.join(out); return s[2:] if s.startswith('+ ') else '-' + s[1:]
hyps = """(S : Shrinker) (u : ℝ → ℝ) (y : ℝ)
    (hK : HasDerivAt S.k (S.m y) y) (hM : HasDerivAt S.m (S.p y / 4) y)
    (hP : HasDerivAt S.p (-(S.k y * S.q y)) y) (hQ : HasDerivAt S.q (1 + S.k y * S.p y) y)
    (hU0 : HasDerivAt u (deriv u y) y) (hU1 : HasDerivAt (deriv u) (iteratedDeriv 2 u y) y)
    (hU2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u y) y)
    (hU3 : HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u y) y)
    (hA : HasDerivAt (gA S u) (-(S.m y * u y) - S.k y * deriv u y) y)
    (hJi : HasDerivAt (gJi S u) (-(gJi S u y ^ 3) *
      (gA S u y * (-(S.m y * u y) - S.k y * deriv u y) + deriv u y * iteratedDeriv 2 u y)) y)"""
args = 'S u y hK hM hP hQ hU0 hU1 hU2 hU3 hA hJi'
lemmas = []; total = 0
for i, lf in enumerate(leaves, 1):
    assert isinstance(lf, ast.BinOp) and isinstance(lf.op, ast.Mult)
    cnode, prod = lf.left, lf.right
    ctext = ast.get_source_segment(sb, cnode)
    cval = sp.nsimplify(eval(ctext.replace('/', '/sp.Integer(1)*sp.Rational(1,1)/')) if False else sp.sympify(ctext))
    fs = factors(prod)
    deriv = sum(sp.Mul(*[D[f] if j == k else S[f] for j, f in enumerate(fs)]) for k in range(len(fs)))
    dexpr = cval * deriv; total += dexpr
    chain = f'({HYP[fs[0]]})'
    for f in fs[1:]: chain = f'({chain}.mul {HYP[f]})'
    chain = f'({chain}.const_mul ({ctext} : ℝ))'
    leaf_lean = unsub(ast.get_source_segment(sb, lf))
    lemmas.append(f"""/-- Term {i} of `kap1s` and its derivative (stage 1, split so that no heartbeat raise is needed). -/
theorem stage1_t{i:02d} {hyps} :
    HasDerivAt (fun y => {leaf_lean})
      ({tolean(dexpr)}) y := by
  exact {chain}.congr_deriv (by simp only [Pi.mul_apply]; ring)
""")
# check against k2fun
k2 = re.search(r'def k2fun \(S : Shrinker\) \(u : ℝ → ℝ\) : ℝ → ℝ := fun y =>\n  (.*)\n', src).group(1)
k2s = sp.sympify(sub(k2).replace('^', '**'), locals=S)
assert sp.expand(k2s - total) == 0, 'sympy mismatch'
sumchain = f'(stage1_t01 {args})'
for i in range(2, 17): sumchain = f'({sumchain}.add (stage1_t{i:02d} {args}))'
stage1 = f"""theorem stage1 {hyps} :
    HasDerivAt (kap1s S u) (k2fun S u y) y := by
  unfold kap1s k2fun
  exact {sumchain}.congr_deriv (by ring)
"""
# replace in source
src2 = src.replace('set_option maxHeartbeats 1000000 in\n/-- `kap1s′`. -/', '/-- `kap1s′`. -/')
a = src2.index('set_option maxHeartbeats 1000000 in\ntheorem stage1')
b = src2.index('/-- `kap1s = k1fun')
src2 = src2[:a] + '\n'.join(lemmas) + '\n' + stage1 + '\n' + src2[b:]
assert 'maxHeartbeats' not in src2
open(sys.argv[2], 'w', encoding='utf-8', newline='\n').write(src2)
print('ok, terms', len(leaves))
