"""own float evaluation: 11 square clauses (NumEITS/FluxShellNumS) and k*u0 (AlphaFields k_u0)"""
import os; os.chdir('R_REDUX2'); exec(open('lib.py').read())
_km=km
def km(x):   # lib tail (s>Sx) replaced by the next WKB order: k ~ (Sx/s)^(1/3) exp(-3(s/4)^(4/3)); m=k'=-k((s/4)^(1/3)+1/(3s)), p=4m'
    o=_km(x); s=np.asarray(x,float)+stip; T=s>Sx; r=(s/4)**(1/3)+1/(3*s); dr=(s/4)**(-2/3)/12-1/(3*s*s); k=o[0]*np.where(T,(Sx/s)**(1/3),1.); o[0]=k; o[1]=np.where(T,-k*r,o[1]); o[2]=np.where(T,4*k*(r*r-dr),o[2]); return o
print('tail check k(30),k(34.25),k(40):',km(np.array([30,34.25,40.]))[0],'300-bit 1.1132382e-18 2.6239632e-22 1.8065610e-27')
lit=rd('EIS/Const.lean'); L=lambda n:float(re.search(r'  %s := (\S+)'%n,lit)[1])
def go(a,b,box,N=4001):
    X=np.linspace(a,b,N); k,m,p,q=km(X); t=theta(X); ct,st=np.cos(t),np.sin(t); P=[psi3(X,d) for d in range(3)]; H=[h2(X,d) for d in range(3)]; o0=box(X); o1=box(X,1); R=dict.fromkeys(('DQ0','DQ1','EA0','EA1'),0.)
    for al in np.linspace(-2.5e-4,2.5e-4,5):
        u=[al*P[j]+al*al*H[j] for j in range(3)]
        for s0 in(-1,-.5,0,.5,1):
            for s1 in(-1,0,1):
                U0,U1=u[0]+o0*s0,u[1]+o1*s1; D=1-k*U0; E=1-k*u[0]; c=(m*U0+k*U1)/D+(m*u[0]+k*u[1])/E
                R['DQ0']=max(R['DQ0'],((q*k*U0/D)**2+(ct*k*U0/D)**2).max())
                g=(m*U0+k*U1)/D**2
                R['DQ1']=max(R['DQ1'],(((1+k*p)*k*U0/D+q*g)**2+(-k*st*k*U0/D+ct*g)**2).max())
                R['EA0']=max(R['EA0'],((u[1]*q*k/D/E)**2+(u[1]*k*ct/D/E)**2).max())
                A=(u[2]*q*k+u[1]*(1+k*p)*k+u[1]*q*m+u[1]*q*k*c)/(D*E); B=(u[2]*ct*k-u[1]*k*k*st+u[1]*ct*m+u[1]*k*ct*c)/(D*E); R['EA1']=max(R['EA1'],(A*A+B*B).max())
    return R
IR=lambda X,d=0:0*X+1e-3
F=lambda X,d=0:0*X+.02 if d else np.where(X<26,.02,.5)
for z,a,b,bx,ks in(('IR',10.25,16.25,IR,('EA0','EA1','DQ0','DQ1')),('ZA',16.25,34.25,F,('EA0','DQ0','DQ1')),('ZB',34.25,60,F,('EA0','DQ0','DQ1'))):
    R=go(a,b,bx)
    for c in ks: l=L(z+'_'+c)**2; print(z,c,'%.6e lit^2 %.6e ratio %.5f'%(R[c],l,R[c]/l))
R=go(57,60,F); print('t_EA1 %.6e lit^2 9.49801563e-87 (author row certified 8.0236e-87) ratio %.5f'%(R['EA1'],R['EA1']/9.49801563018573457e-87))
x=np.linspace(0,60,120001); k=km(x)[0]; print('F-2 max |k u0|, |b|<=1e-3, [0,60]:',max(abs(k*(b*psi3(x,0)+b*b*h2(x,0))).max() for b in np.linspace(-1e-3,1e-3,21)))
