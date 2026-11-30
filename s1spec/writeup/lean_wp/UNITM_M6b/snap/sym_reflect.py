"""UNITM_M6b step 5 precheck: reflection symmetry of Fgr under (m,q,u1,u3) -> -(m,q,u1,u3).
Reads the seven coefficient strings c000..c300 from GraphOpDefs.lean (Lean source, read-only) and checks
Fcore(Ji,al,k,-m,p,-q,u0,-u1,u2,-u3,u4) == Fcore(...) and Fquar(k,p,-q,u0,-u1) == Fquar(k,p,q,u0,u1) with
Ji, al free symbols (both even in u1 in Lean: Jinv uses u1^2, alG has no u1)."""
import re, sys, json, sympy as sp
src = open(sys.argv[1]).read()
Ji, al, k, m, p, q, u0, u1, u2, u3, u4 = sp.symbols('Ji al k m p q u0 u1 u2 u3 u4')
loc = dict(Ji=Ji, al=al, k=k, m=m, p=p, q=q, u0=u0, u1=u1)
C = {}
for name in ['c000','c001','c010','c100','c110','c200','c300']:
    mt = re.search(r'def %s \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\s*\n(.*)\n' % name, src)
    C[name] = sp.sympify(mt.group(1).strip().replace('^', '**'), locals=loc)
Fcore = (C['c000'] + C['c100']*u2 + C['c010']*u3 + C['c001']*u4 + C['c110']*u2*u3 + C['c200']*u2**2
         + C['c300']*u2**3)
Fquar = (p + u0 - u1*q/(1 - k*u0))/4
sub = {m: -m, q: -q, u1: -u1, u3: -u3}
r1 = sp.simplify(Fcore.subs(sub, simultaneous=True) - Fcore)
r2 = sp.simplify(Fquar.subs(sub, simultaneous=True) - Fquar)
# per-coefficient parity: c000,c100,c200,c300,c001 even; c010,c110 odd
par = {n: sp.simplify(C[n].subs(sub, simultaneous=True) - (1 if n in ('c000','c100','c200','c300','c001') else -1)*C[n])
       for n in C}
out = dict(Fcore_diff=str(r1), Fquar_diff=str(r2), coeff_parity={n: str(v) for n, v in par.items()})
out['all_ok'] = r1 == 0 and r2 == 0 and all(v == 0 for v in par.values())
print(json.dumps(out, indent=1))
