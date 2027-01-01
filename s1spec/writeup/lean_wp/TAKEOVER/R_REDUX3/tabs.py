"""own comparison of the Lean tables (ThetaL data, R7Defs multipliers) with the JSON tables the programs read"""
import re,json,glob
from fractions import Fraction as F
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
T=json.load(open('REDUX2/theta/out/table.json'))
src=''.join(open(f).read() for f in glob.glob(L+'ThetaL/*.lean'))
tab=open(L+'ThetaL/Table.lean').read()
def g(n): return json.loads(re.search(r'def %s : List \(List ℤ\) := (\[.*?\])\s*(?=\n\n|\ndef|\n/--|\nend)'%n,tab,re.S)[1])
Y=sum([g('thY%d'%i) for i in range(10)],[]); C=[g('thC%d'%i) for i in range(69)]
for n in ('thY','thC'): print(re.search(r'def %s\b[^\n]*\n?[^\n]*'%n,tab)[0][:400])
print('thY equal',Y==[[int(z) for z in r] for r in T['Y']],len(Y),'thC equal',C==[[[int(z) for z in q] for q in r] for r in T['C']],len(C),'P',T['P'])
J=json.load(open('HULL45/theta7/out/coef.json')); R=open(L+'ThetaL/R7Defs.lean').read(); den=J['den']
ok=True
def mult(n): 
    s=re.search(r'def '+n+r' : Mult :=\s*⟨([^⟩]*)⟩',R).group(1); return [F(z.strip()) for z in s.split(',')]
def jm(d):
    P=d['P'];D=[list(r)+[0]*(3-len(r)) for r in d['D']]; return [F(int(z),den) for z in P[0]+P[1]+D[0]+D[1]]
print('q2',mult('mult_q2')==jm(J['q2']))
for d,n in zip(J['qf'],['pll','plh','phl','phh','nll','nlh','nhl','nhh']): print(n,mult('mult_'+n)==jm(d),d['sg'],d['ca'],d['cb'])
print('c',[str(float(F(int(z),den))) for z in J['c']],[[float(F(int(z),den)) for z in r] for r in J['cg']])
