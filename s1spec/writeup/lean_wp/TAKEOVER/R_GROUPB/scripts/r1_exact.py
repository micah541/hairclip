"""Own exact check (Fractions) from the Lean text of P2/Arith4.lean, P2/Time4.lean (hB), P2A/Run.lean, P2A/Assembly.lean.
Input: printed decimals of P2CERT/out/c4l.json, taken as the values of the Lean fields."""
import json, re, os
from fractions import Fraction as F
H='/mnt/c/Users/micahw/hairclip/'; d=json.load(open(H+'s1spec/writeup/lean_wp/TAKEOVER/P2CERT/out/c4l.json'))
txt=open(H+'lean/CWFlow/Hairclip/P2A/BaseCert.lean').read()
def dec(s):
    s=s.strip()
    return F(s.replace(' ','')) if '/' in s else F(s)
N={k:dec(re.search(r'def '+k+r' : ℝ := ([^\n]+)',txt).group(1)) for k in ('nA0','nA4','nW','nde','nα','nβ','nΦ','nCc','nΦ4','nY0','nD0','nD4','lmaxF')}
print({k:float(v) for k,v in N.items()})
W={k:F(v) for k,v in d['weights'].items()}; K={k:F(v) for k,v in d['const'].items()}; m,n,eta4=K['m'],K['n'],K['eta4']
assert K['Cc']==N['nCc'] and K['Phi4']==N['nΦ4'] and K['alpha']==N['nα'] and K['beta']==N['nβ'] and K['Phi']==N['nΦ'] and K['nY0']==N['nY0'] and K['nD0']==N['nD0'] and K['nD4']==N['nD4']
assert F(d['box']['A0'])==N['nA0'] and F(d['box']['A4'])==N['nA4'] and F(d['box']['W'])==N['nW'] and F(d['box']['de'])==N['nde']
p1,p2,s3,s4,s5=W['p1'],W['p2'],W['c3'],W['c4'],W['c5']
rows=[]; bad=[]
for r in d['rows']:
    G={k:F(v) for k,v in r['G'].items()}; r3,r4,r5,h1,h2,h3=[F(v) for v in r['young']]
    e5=1/r5; f5=(r5+s3+s4+s5)*(r5+s4+s5)*(r5+s5); e4=e5/r4; f4=f5/r4+(r4+s3+s4)*(r4+s4); e3=e4/r3; f3=f4/r3+(r3+s3)
    uD=1+2*p1*e5+p2*e4; uF=2*p1*f5+p2*f4; hD=G['g4']*e4+G['g3']*e3; hF=G['g4']*f4+G['g3']*f3+(G['g2']+G['kk2']*G['qJ'])+G['g1']; a2=G['a2']
    cDD=p2*e5**2+p2*e4+uD*hD+3*a2*e4*e3+n*e4**2
    cDF=2*p2*e5*f5+p2*f4+uD*hF+uF*hD+2*a2*(e5+p1*e4)+3*a2*(e4*f3+f4*e3)+2*n*e4*f4
    cFF=p2*f5**2+uF*hF+2*a2*(f5+p1*f4)+3*a2*f4*f3+n*f4**2
    Kf=cDF**2/(4*h1)+cFF+h3*uF**2; Ks=uD**2/(4*h2)+1/(4*h3)
    L=dict(hD=(cDD+h1+h2,F(1)),hm=(N['nα']/2+eta4/2,m),hC=(Kf*G['kF']+(10*G['gk']*G['gx'])**2/(2*eta4),N['nCc']/2),hB=(Kf*G['kF'],N['nCc']/2),hPhi=(Kf*G['dF']+2*Ks*G['R2']**2,N['nΦ4']))
    if not all(a<=b for a,b in L.values()) or min(r3,r4,r5,h1,h2,h3)<=0: bad.append((r['slab'],{k:float(b/a) for k,(a,b) in L.items()}))
    rows.append((r['slab'],{k:float(b/a) for k,(a,b) in L.items()},float(Kf),float(Ks),r['Kf'],r['Ks']))
print('slabs',len(rows),'bad with the printed decimals:',bad)
for k in ('hD','hm','hC','hB','hPhi'): print(k,'min room',min((x[1][k],x[0]) for x in rows))
for x in rows:
    if x[0] in (2,18,180): print(x)
A0,A4,D0,D4,P,P4,C,a,b,Y=[N[k] for k in ('nA0','nA4','nD0','nD4','nΦ','nΦ4','nCc','nα','nβ','nY0')]
y=F(1,10**28)+179*(2*A0*D0+D0**2)+2*P/a; print('Y0 sum',float(y),'<= nY0',y<=Y,'room',float(Y/y),' nY0<A0^2',Y<A0**2,float(A0**2/Y))
z=F(1,10**16)+179*(2*A4*D4+D4**2)+C*(Y/b)+(C*Y+2*P4)/a; E=F('1.35e-6')**2; print('Z0 sum',float(z),'<=1.35e-6^2',z<=E,'room',float(E/z),' parts CcY/b',float(C*Y/b),'CcY/a',float(C*Y/a),'2Phi4/a',float(2*P4/a),' 1.35<1.4 strict',E<A4**2)
n_=[F('1.1e-12'),F('4.14564e-11'),F('1.48725e-9'),F('4.96702e-8'),F('1.35e-6')]; s=[None,F('1.61'),F('2.29'),F('5.4')]
for j in (1,2,3): q=n_[j-1]*n_[j+1]+s[j]*n_[j-1]*n_[j]; print('final chain',j,q<n_[j]**2,float(n_[j]**2/q))
AA=[F(d['box'][f'A{j}']) for j in range(5)]
for j in (1,2,3): q=AA[j-1]*AA[j+1]+s[j]*AA[j-1]*AA[j]; print('bootstrap chain',j,q<AA[j]**2,float(AA[j]**2/q))
