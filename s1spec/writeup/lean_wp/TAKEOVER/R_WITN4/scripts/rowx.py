"""Item 4. (a) every row of RowData.lean against the stored strings (c1, c3, c4n2), all 179 slabs, direction per field, exact.  (b) slabs 2, 40, 80, 130, 180 at 2 times: the numbers of the row against values of the base recomputed with lb.py from the Lean text
(necessary conditions: pointwise smallest majorant u_a on y<=1.02 l; integrals by Gauss points) [float quadrature]."""
import sys,re; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts'); sys.argv=['x']
from lb import *
import hashlib,math
LN='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2W2/RowData.lean'; txt=open(LN).read()
FL=[(a,int(k),int(e)) for a,k,e in re.findall(r'(\w+) := \(\(v.getD (\d+) 0 : ℕ\) : ℚ\) / 10 \^ (\d+)',txt)]; assert [k for _,k,_ in FL]==list(range(50)); RW=[]
for p in range(6): b=re.search(r'def rowD%d : List \(List ℕ\) := \[(.*?)\]\n\n'%p,txt,re.S).group(1)+']'; RW+=[list(map(int,q.split(','))) for q in re.findall(r'\[([0-9, ]+)\]',b)]
assert len(RW)==179 and all(len(r)==50 for r in RW); R_=[{a:Fr(r[k],10**e) for a,k,e in FL} for r in RW]
J=lambda f:{d['slab']:d for d in map(json.loads,open(T+'P2CERT/out/'+f))}
C1,C3=J('c1_run1.jsonl'),J('c3_run1.jsonl'); N={r['slab']:r for r in json.load(open(T+'WITN2/out/c4n2_run1.json'))['rows']}; bad=[]; mr={}
def up_(nm,i,a,b):
    a,b=Fr(a),Fr(b)
    if not a<=b: bad.append((nm,i,float(a),float(b)))
    if a>0: mr[nm]=min(mr.get(nm,9e99),float(b/a))
qA=[Fr(11,10**13),Fr(4123281,10**17),Fr(739593,5*10**14),Fr(310477,625*10**10),Fr(14,10**7)]
for i in range(2,181):
    r=R_[i-2]; c=C1[i]; n=N[i]; m=c['norms']; assert c['ok'] and all(C3[i]['ok'].values()) and all(n['ok'].values())
    up_('l0',i,r['l0'],c['l'][0]); up_('l1',i,c['l'][1],r['l1'])
    for k,q in dict(kz='kz',K3='K3',K3z='K3z',e1='e1',e2='e2',H0='H0',H1='H1',H2='H2',gk='xk',kw='kw').items(): up_(k,i,m[q],r[k])
    up_('Ak',i,c['zone']['A4'],r['Ak']); up_('s1',i,C3[i]['n1'],r['s1']); up_('s2',i,C3[i]['n2'],r['s2']); up_('R2',i,C3[i]['n3'],r['R2']); up_('R2c4',i,n['Gx']['R2'],r['R2']); up_('j1',i,2*Fr(m['dk']),r['j1']); up_('gx',i,m['qF'],r['gx']); up_('kk2',i,m['qR'],r['kk2'])
    for a,b in (('m','mx'),('rm','rmx'),('f','f'),('j2','q2x')): up_(a,i,n[b],r[a])
    up_('dX',i,n['Dx']['X'],r['dX'])
    for a in ('g1','g2','g3','g4','a2','kk2','gx'): up_(a+'_x',i,n['Gx'][a],r[a])
    l0,l1=r['l0'],r['l1']
    up_('A1',i,Fr(268,10),r['A1']*l0**2); up_('A3',i,66,r['A3']*l0**3); up_('A4',i,1200,(r['A4']-r['Ak'])*l0**4); up_('d1',i,Fr(216,100),r['d1']*l0)
print('strings',len(bad),bad[:5],mr,flush=True)
# (b)
K1,K2,K3=Fr(195,100),Fr(263,100),Fr(292,100); CU=[None,K1*qA[1]**2+2*qA[1]*qA[2],K2*qA[2]**2+2*qA[2]*qA[3],K3*qA[3]**2+2*qA[3]*qA[4]]; CUf=[0]+[float(v) for v in CU[1:]]; GL=[(float(a),float(b)) for a,b in (arb.legendre_p_root(8,k,weight=True) for k in range(8))]
out={}
for i in (2,40,80,130,180):
    r={k:float(v) for k,v in R_[i-2].items()}
    for tm in ((982986695892350/2**50,1.) if i==2 else (0.,1.)):
        B=Base(i,arb(tm),128); l=float(B.l); kn=[float(x) for x in B.x]; pts=sorted(set(kn+[2*l-x for x in kn if .1*l<=x<l]+[1.02*l,1.9*l,16.])); pts=[p for p in pts if p<=1.9*l+1e-9]; S=dict.fromkeys(('kz','K3','K3z','gk','kwn','e1','kk2','gx','j1','rm','j2','f'),0.); M=dict.fromkeys(('g1','g2','g3','g4','a2','m','dX','Ak','km'),0.); S2=0.; h5=float
        for a,b in zip(pts,pts[1:]):
            if b-a<1e-12: continue
            ns=3
            for q in range(ns):
                for x,wt in GL:
                    a_=a+(b-a)*q/ns; h=(b-a)/ns; y=a_+h*(1+x)/2; W_=wt*h/2; k=[None]+[float(B.rf(j,y)) for j in range(1,6)]; wy=float(w(arb(y))); s=1+y*y/64; z=float(cz(B.l,arb(y))) if y>1.02*l else 1.; zone=y>1.02*l
                    if not zone: u=[0]+[math.sqrt(CUf[j]/(wy*s**j*math.sqrt(s))) for j in (1,2,3)]
                    else:
                        Y=2*l-y; wr=float(w(arb(Y))); sr=1+Y*Y/64; km_=[abs(float(B.rf(j,Y))) for j in (1,2,3)]; kap=18.9/r['l1']; sl=(11e-4,2.5,7000.)
                        u=[0]+[max(math.sqrt(CUf[j]/(wy*s**j*math.sqrt(s))),math.sqrt(CUf[j]/(wr*sr**j*math.sqrt(sr)))+2*(km_[j]+sl[j]/l**(j+1))/kap/math.sqrt(float(w(B.l)))*r['Lb']) for j in (1,2)]+[math.sqrt(CUf[3]/(wy*s**3*math.sqrt(s)))]
                    t4=(math.sqrt(s)*z)**4; S2+=W_*u[2]**2
                    S['gk']+=W_*wy*(y*k[1])**2; S['kwn']+=W_*wy*k[1]**2; S['K3z' if zone else 'K3']+=W_*k[4]**2/wy; S['kk2']+=W_*wy*(t4*k[3])**2; S['gx']+=W_*wy*(t4*(y*k[5]+4*k[4]))**2; S['j1']+=W_*4*k[2]**2/wy; S['rm']+=W_*(2*abs(k[2])*u[2]+u[2]**2); S['j2']+=W_*u[2]**2/wy; S['f']+=W_*wy*k[1]**2*S2**2
                    if zone: S['kz']+=W_*wy*k[1]**2; S['e1']+=W_*(wy*z*(1-z)*y*k[1])**2/float(w(2*B.l-arb(y))); M['Ak']=M['Ak']
                    K=[abs(v) if v is not None else 0 for v in k]; M['km']=max(M['km'],K[1]); M['m']=max(M['m'],u[1]); M['dX']=max(M['dX'],2*K[2]*u[2]+u[2]**2); M['g4']=max(M['g4'],s*(K[1]+u[1])**2); M['g3']=max(M['g3'],s**1.5*(4*K[1]+6*u[1])*(K[2]+u[2]))
                    M['g2']=max(M['g2'],s*s*(abs(2*k[2]**2+4*k[1]*k[3])+4*K[2]*u[2]+2*u[2]**2+6*u[1]*K[3])); M['g1']=max(M['g1'],s*s*(abs(4*k[2]*k[3]+2*k[1]*k[4])+2*K[2]*u[3]+2*u[2]*K[3]+2*u[2]*u[3]+u[1]*K[4])); M['a2']=max(M['a2'],s**2.5*2*(K[2]+u[2])*(K[3]+u[3]))
        q={k:(r['kw'] if k=='kwn' else r[k])/math.sqrt(v) for k,v in S.items() if k!='rm'}; q['rm']=r['rm']/S['rm']; q.update({k:r[k]/v for k,v in M.items() if k not in('Ak','km')}); q['km']=5.61/M['km']; q['l0']=l/r['l0']; q['l1']=r['l1']/l
        out['%d@%.3f'%(i,tm)]=q; print(i,tm,'min',sorted((round(v,6),k) for k,v in q.items())[:6],flush=True)
json.dump(dict(sha=hashlib.sha256(open(LN,'rb').read()).hexdigest(),string_bad=bad,string_min_ratio=mr,base=out,min_base=min((v,k,s) for s,q in out.items() for k,v in q.items())),open(T+'R_WITN4/out/rowx.json','w'),indent=0)
