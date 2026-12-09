from fractions import Fraction as F
import json,re,sys
c4=json.load(open('/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json'))['res']
print(list(c4.keys()))
src=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/TipRay/ChartNum.lean').read()
m=re.search(r'def AshK.*?!\[(.*?)\]',src); A=[F(x.strip()) for x in m.group(1).split(',')]
g=lambda n: F(re.search(r'def %s : ℝ := (\S+)'%n,src).group(1))
def up(v):
    if isinstance(v,dict):
        for k in ('up','upper','hi'):
            if k in v: return F(v[k])
        raise SystemExit(str(v))
    return F(v)
ok=True
for i in range(5):
    u=up(c4['Abar'][i]); ok&=A[i]>=u; print('A',i,A[i]>=u)
for key,n in (('22','Bsh22'),('32','Bsh32'),('33','Bsh33'),('42','Bsh42'),('43','Bsh43'),('44','Bsh44')):
    u=up(c4['Bbar'][key]); ok&=g(n)>=u; print(n,g(n)>=u)
for key,n in (('B422','Bsh422'),('e','eSh'),('eps_c','epsSh'),('rho_meas','rhoSh')):
    u=up(c4[key]); ok&=g(n)>=u; print(n,g(n)>=u, float(u))
print('boxes',c4.get('boxes'), c4.get('shell'))
n1=json.load(open(sys.argv[1])); R=n1['ramp']; C=n1['core']
sa=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/SA/Consts.lean').read()
s=lambda n: F(re.search(r'def %s : ℝ := (\S+)'%n,sa).group(1))
pairs=[('chiR%d'%k,R['sup_add'][k]) for k in range(4)]+[('XR%d'%k,R['X_W'][k]) for k in range(4)]+[('b22R',R['beta22']),('b32R',R['beta32']),('b33R',R['beta33']),('db22R',R['Dbeta22']),('epsR',R['eps']),('eR',R['e']),('rhoR',R['rho_meas']),('chiC0',C['sup_add'][0]),('chiC1',C['sup_add'][1]),('eC',C['e'])]
for n,v in pairs:
    o=s(n)>=F(v); ok&=o; print(n,o,float(s(n)/F(v)-1))
print('verifier',n1['verifier'])
print('ALL',ok)
