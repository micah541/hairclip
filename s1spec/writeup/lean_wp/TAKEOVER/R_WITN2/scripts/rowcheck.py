"""[exact] R_WITN2: rows of P2W2/RowData.lean read from the Lean text; Row.OK written again from Row.lean; every entry against the certified numbers (own derivation of directions).
Also: Lb/sqrt(w(l)) of the row against the factor Lbr used by c4n2 for the zone majorants; mu; ranges of l."""
import re,json,sys
from fractions import Fraction as Q
H='/mnt/c/Users/micahw/hairclip/'; T=H+'s1spec/writeup/lean_wp/TAKEOVER/'; L=H+'lean/CWFlow/Hairclip/P2W2/'
t=open(L+'RowData.lean').read()
fld=re.findall(r'^  (\w+) := \(\(v\.getD (\d+) 0 : ℕ\) : ℚ\) / 10 \^ (\d+)',t,re.M)
fields=re.findall(r'^  (\w+) : ℚ$',open(L+'Row.lean').read().split('structure Row where')[1].split('/-! ### Common')[0],re.M)
print('Row.of covers all fields:',sorted(f for f,_,_ in fld)==sorted(fields),len(fields),'indices distinct:',sorted(int(k) for _,k,_ in fld)==list(range(len(fld))))
parts=dict(re.findall(r'^def rowD(\d) : List \(List ℕ\) := \[\n(.*?)\]\n\n',t,re.M|re.S))
raw=[]
order=re.search(r'def rowD : List \(List ℕ\) := (.*)',t).group(1); print('order:',order)
for p in re.findall(r'rowD(\d)',order): raw+=[[int(x) for x in g.split(',')] for g in re.findall(r'\[([\d, ]+)\]','\n'.join([parts[p]+']']))]
print('rows',len(raw),set(map(len,raw)))
rows=[{f:Q(v[int(k)],10**int(e)) for f,k,e in fld} for v in raw]
A0,A1,A2,A3,A4=Q(11,10**13),Q(4123281,10**17),Q(739593,5*10**14),Q(310477,625*10**10),Q(14,10**7); W=Q(5,10**5); de=Q(35,10**15)
CU=[None,Q(195,100)*A1**2+2*A1*A2,Q(263,100)*A2**2+2*A2*A3,Q(292,100)*A3**2+2*A3*A4]; dl=101*Q(8,10**8)*(1000*de)**2; Elo,Ehi=Q(8579398,10**8),Q(8579399,10**8)
def OK(r):
    class R: pass
    o=R(); o.__dict__.update(r); c={}
    sg=['kz','K3','K3z','e1','e2','gk','kw','m','rm','f','mu','Lb','uk','j1','j2','g1','g2','g3','g4','a2','kk2','gx','R2','Ak','s1','s2']; pos=['s','s5','t','y0','y1','q1','r3','r4','r5','h1','h2','h3']
    c['signs']=all(r[k]>=0 for k in sg) and all(r[k]>0 for k in pos) and 444<=o.l0<=o.l1<=371000 and o.gk<=Q(19,10) and o.m<=1
    c['z']=Q(268,10)<=o.A1*o.l0**2 and 66<=o.A3*o.l0**3 and 1200<=(o.A4-o.Ak)*o.l0**4 and Q(216,100)<=o.d1*o.l0
    kap=Q(189,10)/o.l1
    c['mu']=(2/o.l0*A0**2+2*A0*A1)**2*o.l1**5<=Elo*o.mu**4; c['Lb']=Ehi*(o.mu+1000*de)**4<=o.Lb**4*o.l0**5
    c['uk']=CU[1]**2*(o.l1*(1+W))**5<=Elo*(1+(o.l0*(1-W))**2/64)**3*o.uk**4
    for m,s in ((0,Q(11,10**4)),(1,Q(5,2)),(2,Q(7000))): c[f'sl{m}']=CU[m+1]**2*64**(2*m+3)*o.l1**3<=Elo*Q(999,10**4)**(4*m+1)*s**4
    c['pos']=de+o.mu<kap*(W/2*o.l0)
    Gm=10*o.gk*A0;q=Q(7,10)+2*o.d1;L0=Q(101,100)*(2/o.l0+o.t);L1=Q(101,100)/o.t
    G0=o.A1*o.s/4+o.A3/2+o.A4+o.kz*o.K3z/o.s5;G1=o.A1+o.A3/2;G2=o.A1/(4*o.s);F0=10*o.gk*Q(69,10)*A0/2;cn=Q(561,100)*o.m+o.m**2/3;F1=cn*(1+q/2)+o.rm/2
    P=80*o.e1**2+2*G0+o.kz*(2*o.K3+o.K3z*o.s5)+3*F0+cn*q/2+o.rm/2;Rr=2*G1+3*F1
    Lq=80*o.e2**2+2*o.H0**2*(G0+F0)+2*o.H1**2*(G1+F1)+2*o.H2**2*G2;t2=o.s2+o.f+o.d1*o.s1;R1=Rr+Lq*L1+o.y1
    c['P']=P+Lq*L0+o.y0+R1*(Q(27,100)+1/(2*o.q1))<=Q(1,50);c['Q']=2*G2+R1*(o.q1/2)<=Q(1,40);c['R1']=R1>=0
    c['Phi']=o.s1**2/(4*o.y1)+t2**2/(4*o.y0)+Lq*dl<=Q(412,10**28)
    k=3+2*o.H1**2*L1
    c['kF']=all(v<=o.kF for v in (k/2,k*Q(77,100)+2*o.H1**2*L0,3+o.H2**2*L1,2*o.H2**2*(L0+L1*Q(77,100))));c['dF']=2*o.H1**2*dl<=o.dF and 2*o.H2**2*dl<=o.dF
    S3,S4,S5=Q(94,100),Q(3,2),Q(22,10);p1,p2,n=Q(29,10),Q(73,10),Q(9,20)
    e5=1/o.r5;f5=(o.r5+S3+S4+S5)*(o.r5+S4+S5)*(o.r5+S5);e4=e5/o.r4;f4=f5/o.r4+(o.r4+S3+S4)*(o.r4+S4);e3=e4/o.r3;f3=f4/o.r3+o.r3+S3
    uD=1+2*p1*e5+p2*e4;uF=2*p1*f5+p2*f4;hD=o.g4*e4+o.g3*e3;hF=o.g4*f4+o.g3*f3+o.g2+o.kk2*(o.j1+o.j2)+o.g1
    cDD=p2*e5**2+p2*e4+uD*hD+3*o.a2*e4*e3+n*e4**2;cDF=2*p2*e5*f5+p2*f4+uD*hF+uF*hD+2*o.a2*(e5+p1*e4)+3*o.a2*(e4*f3+f4*e3)+2*n*e4*f4
    cFF=p2*f5**2+uF*hF+2*o.a2*(f5+p1*f4)+3*o.a2*f4*f3+n*f4**2;Kf=cDF**2/(4*o.h1)+cFF+o.h3*uF**2;Ks=uD**2/(4*o.h2)+1/(4*o.h3)
    c['hD']=cDD+o.h1+o.h2<=1;c['hC']=Kf*o.kF+(10*o.gk*o.gx)**2/Q(2,10)<=24*10**9;c['hB']=Kf*o.kF<=24*10**9;c['hPhi']=Kf*o.dF+2*Ks*o.R2**2<=Q(7,10**15)
    c['damp']=Q(7,2)*(o.dX+Gm)+(Q(121,100)*o.rm+20*Gm)/2<=Q(1,100);c['cut']=o.rm+Gm*Q(19,10)*o.l1<=Q(1,100);return c
rd=lambda f:{d['slab']:d for d in map(json.loads,open(T+'P2CERT/out/'+f))}
C1,C3=rd('c1_run1.jsonl'),rd('c3_run1.jsonl');N=json.load(open(T+'WITN2/out/c4n2_run1.json'));N2=json.load(open(T+'WITN2/out/c4n2_run2.json'));R={r['slab']:r for r in N['rows']}
print('c4n2 rows equal in both runs:',N['rows']==N2['rows'],'all C1 ok',all(d['ok'] for d in C1.values()),'C3 ok',all(all(d['ok'].values()) for d in C3.values()),'c4n2 ok',all(all(r['ok'].values()) for r in N['rows']))
bad=[];w={};q=lambda v:Q(str(v));lb=[]
def ge(n,i,a,b,direct=1):
    if not (a>=b if direct>0 else a<=b): bad.append((i,n,float(a),float(b)))
    if a>0 and b>0:
        r=float(a/b) if direct>0 else float(b/a); w.setdefault(n,[]).append((r,i))
for i,r in zip(range(2,181),rows):
    for k,v in OK(r).items():
        if not v: bad.append((i,'OK:'+k))
    d,n=C1[i],R[i];nm={k:q(v) for k,v in d['norms'].items()};G=n['Gx'];pad=1+Q(1,10**8)*Q(8380,10000)
    ge('l0',i,r['l0'],q(d['l'][0]),-1);ge('l1',i,r['l1'],q(d['l'][1]))
    for k in ('kz','K3','K3z','e1','kw','H0','H1','H2','e2'): ge(k,i,r[k],nm[k]*(pad if k in('H0','H1','H2','e2') else 1))
    ge('gk',i,r['gk'],nm['xk']);ge('j1',i,r['j1'],2*nm['dk']);ge('Ak',i,r['Ak'],q(d['zone']['A4']));ge('kk2',i,r['kk2'],nm['qR']);ge('gx',i,r['gx'],nm['qF'])
    ge('s1',i,r['s1'],q(C3[i]['n1']));ge('s2',i,r['s2'],q(C3[i]['n2']));ge('R2',i,r['R2'],q(C3[i]['n3']))
    ge('m',i,r['m'],Q(n['mx']));ge('rm',i,r['rm'],Q(n['rmx']));ge('f',i,r['f'],Q(n['f']));ge('j2',i,r['j2'],Q(n['q2x']));ge('dX',i,r['dX'],Q(n['Dx']['X']))
    for k in ('g1','g2','g3','g4','a2'): ge(k,i,r[k],Q(G[k]))
    ge('kap18.9/l1+uk<=19/l1',i,Q(1,10)/r['l1'],r['uk'])
    # zone factor: c4n2 uses (mub+1000de) sqrt(w(l0)/w(l1)), w = sqrt(EW) x^(-5/2); Lean: Lb/sqrt(w(l)) with l <= row l1, fourth powers
    mub=Q(n['mub']);lc0,lc1=q(d['l'][0]),q(d['l'][1])
    # Lb^4/w(l)^2 = Lb^4 l^5/EW <= (mub+..)^4 (l1/l0)^5
    a=r['Lb']**4*lc1**5/Elo;b=(mub+1000*de)**4*(lc1/lc0)**5;lb.append((float(b/a)**.25,i))
    if not a<=b: bad.append((i,'Lb vs Lbr',float((a/b))**.25))
print('bad',len(bad),bad[:20]);print('smallest ratio row/certified:',{k:min(v) for k,v in w.items()});print('largest ratio:',{k:max(v) for k,v in w.items()});print('Lbr(c4n2)/Lean factor min',sorted(lb)[:5])
c=[(R[i]['slab'],) for i in ()]
print('l ranges chain: l0<=l1 and l1(i)~l0(i+1):',max(abs(float(q(C1[i]['l'][1])/q(C1[i+1]['l'][0])-1)) for i in range(2,180)))
