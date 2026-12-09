import re, json, sys
from fractions import Fraction as F
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
src=open(L+'Flux3/ShellNum.lean').read()
J=json.load(open('/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json'))
res=J['res']
def get(key):
    o=J
    for part in key.split('.'):
        if isinstance(o,dict) and part in o: o=o[part]
        else: return None
    return o
# parse defs with preceding @cert key
pat=re.compile(r'@cert file=\S+ key=(\S+) raw=(\S+) lit=(\S+) dir=up kind=c -/\ndef (\w+) : ℝ := (\S+)')
lit={}
bad=0
for m in pat.finditer(src):
    key,raw,l,name,val=m.groups()
    lit[name]=F(val)
    assert l==val
    o=get(key)
    if o is None:
        # try keys with dots like Gamma0.0,0 / z.1
        print('nokey',key); bad+=1; continue
    v=o['up'] if isinstance(o,dict) and 'up' in o else o
    if isinstance(v,dict): print('dict',key,list(v)[:5]); continue
    ex=F(float(v))
    st='OK' if F(val)>=ex else 'LOW'
    if st!='OK' or name in('c0p',): print(name,key,val,repr(v),st, o if name=='c0p' else '')
    if st!='OK': bad+=1
print(len(lit),'literals; bad',bad)
json.dump({k:str(v) for k,v in lit.items()},open('fsl.json','w'))
# cross-relations in certificate: C1_OR, X2 coef, x3, K0nl coefs, K0w, kappa0
s1=F(6,10)/F(5475,100)
f=lit
print('c1bar room', float(f['c1bar']-(f['t_c_a']+f['t_c_b']*s1)))
kap0=[f['G00']+f['G10']/(2*F(3,4))+f['G20']/(2*F(3,4)), f['G10']*F(3,4)/2+f['G21']/(2*F(1,2)), f['G20']*F(3,4)/2+f['G21']*F(1,2)/2]
print('kap0F',[float(k) for k in kap0],'cert',[r['up'] for r in res['kappa0']])
# ConstsR
c=open(L+'Flux2/ConstsR.lean').read(); c0=open(L+'Flux2/Consts.lean').read()
def lits(txt,ns):
    blk=txt.split('namespace '+ns)[1].split('end '+ns)[0]
    return {m.group(1):F(m.group(2)) for m in re.finditer(r'def (\w+) : ℝ := (\S+)',blk)}
R=lits(c,'HairLitR'); H=lits(c0,'HairLit')
N0,N1,N2=R['N0bar'],R['N1bar'],R['N2bar']
a=F(1,10**6); om=f['omW']; h=F(1,2)
K0=kap0[0]*N0**2+kap0[1]*N1**2+kap0[2]*N2**2+(N1+f['kap2']*N0)*((f['t_d010']+f['t_d110']*s1)*N2+(f['t_d100']+f['t_d200']*s1+f['t_d300']*s1**2)*N1+f['t_A1']*N0+f['t_A0']*h*om)+N0*h*om*(f['c0p']+2*a*f['t_EA1'])
print('K0form',float(K0),'K0bar',float(R['K0bar']),'room',float(R['K0bar']/K0-1))
D=f['fa2']*N2+f['fa1']*N1+f['fa0']*N0
print('Dform',float(D),'Dpt',float(R['Dpt']),'room',float(R['Dpt']/D-1))
jb=1+f['cbar']
X=((jb*6*f['z2']+f['c1bar']*3*f['z1']+(f['t_d010_a']+f['t_d010_b']*s1+f['t_d100'])+2*f['t_d200']*s1+(f['t_d110_a']+f['t_d110_b']*s1)*s1+3*f['t_d300']*s1**2)*N2
 +(jb*4*f['z3']+f['c1bar']*3*f['z2']+f['k2']*2*f['z1']+(f['t_d100_a']+f['t_d100_b']*s1)+(f['t_d200_a']+f['t_d200_b']*s1)*s1+(f['t_d300_a']+f['t_d300_b']*s1)*s1**2+f['t_A1'])*N1
 +(f['X0lin']+f['c1bar']*f['z3']+f['k2']*f['z2']+f['t_B1'])*N0+(f['t_B0']+f['c0p']+2*a*f['t_EA1'])*h*om)
print('Xform',float(X),'Xpt',float(R['Xpt']),'room',float(R['Xpt']/X-1))
x3=4*f['z1']*jb+f['t_d010']+f['t_d110']*s1
print('x3form',float(x3),'FC.x3',float(H['x3']),'room',float(H['x3']/x3-1))
print('fa3',float(f['fa3']),'a3',float(H['a3']),float(H['a3']/f['fa3']-1))
print('d110',float(f['t_d110']),float(H['d110']),float(H['d110']/f['t_d110']-1))
print('omW2<=omW^2',f['omW2']<=om**2, 't_c<=cbar',f['t_c']<=f['cbar'])
print('cert X2 coef',{k:v['up'] for k,v in res['X2_pt_coef'].items()},'x3',res['x3']['up'])
print('cert K0w',res['K0w_coef']['up'], 'sup_c0p',res['sup_c0p'])
