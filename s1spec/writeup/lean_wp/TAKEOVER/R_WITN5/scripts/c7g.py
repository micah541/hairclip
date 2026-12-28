"""StartCert (P2W3/Start.lean) on c7G_table.json: own parser; d0, d4 on WHOLE cells (Taylor of degree K at the midpoint of the printed cell + remainder by sum |c_n|(n a0)^(K+1)); modes and L96 from End96Data.lean; sums exact."""
import sys,re; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts'); sys.argv=['x']
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5/scripts/'); from lb import *
import time,hashlib
from flint import arb_mat
t0=time.time(); PR=256; up=lambda v:abs(v).upper()
def P(s):
    if '/2^' in s: a,b=s.split('/2^'); return Fr(int(a),2**int(b))
    return Fr(s)
F_=json.load(open(T+'WITN3/out/c7G_table.json')); n=sum(1 for k in F_ if k.startswith('x.'))-1; assert F_['x.%d'%n]=='19/10*l' and len(F_)==5*n+1; x=[P(F_['x.%d'%j]) for j in range(n)]; G=lambda k:[P(F_['%d.%s'%(j,k)]) for j in range(n)]; S0,S4,V0,V4=map(G,('S0','S4','V0','V4'))
txt=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/Cert4Split/End96Data.lean').read(); MO=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\(\s*(\d+),\s*(-?\d+),\s*(-?\d+)\)',txt)]; assert len(MO)==2800
ql=lambda nm:Fr(re.search('def %s : ℚ := ([0-9 /]+)'%nm,txt).group(1).replace(' ','')); Llo,Lhi=ql('L96_lo_q'),ql('L96_hi_q')
ctx.prec=PR; A_=lambda q:q if isinstance(q,arb) else arb(q.numerator)/q.denominator
B=Base(2,arb(982986695892350)/arb(2)**50,PR); ctx.prec=PR; l,lam=B.l,B.lam; the=B.th0[-1]; a0=2*arb.pi()*lam/A_(Llo); XE=l*19/10; bad=[]; room={}
def le(nm,a,b,c=None,strict=False):
    a,b=A_(a),A_(b); ok=(a<b if strict else a<=b)
    if not ok: bad.append((nm,c,float(a),float(b)))
    if ok and float(a)>0 and float(b)>0: r=float((b/a).lower()); room[nm]=min(room.get(nm,(9e99,0)),(r,c))
le('lam0',arb(0),lam,None,True); le('lam',lam,Fr(5246,100000)); le('l1',l,Fr(461))
for L in (Llo,Lhi): le('len',up(A_(L)/(2*lam)-l),l*Q(5,10**5))
assert x[0]==0; X=[A_(v) for v in x]+[XE]
for j in range(n): le('mono',X[j],X[j+1],j) if j==n-1 else (bad.append(('mono',j,0,0)) if not x[j]<=x[j+1] else 0)
K=34; KP=K+1; cn=[arb(m)*arb(2)**e for _,m,e in MO]; nn=[k for k,_,_ in MO]
rows=[]; cur=cn[:]
MAT={0:[],1:[]}
for k in range(KP):
    MAT[k%2].append([c for c in cur]); cur=[c*(k_*a0) for c,k_ in zip(cur,nn)]
TA=sum((abs(c) for c in cur),arb(0)).upper()        # sum |c_n| (n a0)^(K+1)
MM={q:arb_mat(MAT[q]) for q in (0,1)}
print('modes',len(MO),max(nn),'n',n,'T(K+1)',TA.str(5),'lam room',(Q(5246,100000)/lam).str(12),flush=True)
def ref(e,m,hw,j,r):
    """base part as polynomial in u in [-1,1] (cell m+-hw), element e; r: reflected"""
    if not r:
        c0=(m-B.x[e])/B.h[e]; s=hw/B.h[e]; return B.I[e](arb_poly([c0,s]))*B.h[e]+B.th0[e] if j==0 else B.D[e][j-1](arb_poly([c0,s]))*(1/B.h[e]**(j-1))
    c0=(2*l-m-B.x[e])/B.h[e]; s=-hw/B.h[e]; return 2*the-(B.I[e](arb_poly([c0,s]))*B.h[e]+B.th0[e]) if j==0 else -(B.D[e][j-1](arb_poly([c0,s]))*(1/B.h[e]**(j-1)))      # j=4: (-1)^(j+1)=-1
def psup(p,NS=16):
    v=arb(0)
    for z in range(NS): c=p(arb_poly([Q(2*z+1-NS,NS),Q(1,NS)])).coeffs(); v=v.max(sum((up(y) for y in c),arb(0)).upper())
    return v
q0m=q4m=0.; ovm=0.; fac=[arb(1)]
for k in range(1,K+3): fac.append(fac[-1]*k)
for i in range(0,n,71):
    js=range(i,min(n,i+71)); ms=[(X[j]+X[j+1])/2 for j in js]; al=[arb.pi()+a0*m for m in ms]
    SN=arb_mat([[(a*k).sin() for a in al] for k in nn]); CS=arb_mat([[(a*k).cos() for a in al] for k in nn]); EV,OD=MM[0]*SN,MM[1]*CS
    for q,j in enumerate(js):
        m=ms[q]; hw=((X[j+1]-X[j])/2); hu=hw.upper(); C=[(EV[k//2,q] if k%2==0 else OD[k//2,q])*(1,1,-1,-1)[k%4] for k in range(KP)]     # d^k/dx^k of sum c_n sin(n(pi+a0 x))
        p0=arb_poly([-(C[k]/fac[k])*hw**k for k in range(KP)])-arb_poly([a0*m,a0*hw]); p4=arb_poly([-(C[k+4]/fac[k])*hw**k for k in range(KP-4)]); r0=TA*hu**KP/fac[KP]; r4=TA*hu**(KP-4)/fac[KP-4]
        rf=not (m<l); mm=2*l-m if rf else m; e=B.el(mm); lo,hi=(2*l-X[j+1],2*l-X[j]) if rf else (X[j],X[j+1]); ov=max(float((B.x[e]-lo).upper()),float((hi-B.x[e]-B.h[e]).upper())); ovm=max(ovm,ov); pad=arb('1e-28') if ov<1e-20 else arb('nan')
        # rf0: th0 minus? see Start.lean: rf0 th l the = th 0 (y<=l), 2 the - th 0 (2l-y)
        a_,b_=psup(p0-ref(e,m,hw,0,rf))+r0+pad,psup(p4-ref(e,m,hw,4,rf))+r4+pad; le('d0',a_,S0[j],j); le('d4',b_,S4[j],j); q0m=max(q0m,float(a_/A_(S0[j]))); q4m=max(q4m,float(b_/A_(S4[j])))
        wa=w(X[j]); za=cz(l,X[j]); le('w0',wa*za**2,V0[j],j); le('w4',wa*sg(X[j+1])**4*za**8,V4[j],j)
    if i%1420==0: print(i,round(time.time()-t0),len(bad),bad[-1:],q0m,q4m,ovm,flush=True)
D=[x[j+1]-x[j] for j in range(n-1)]; j=n-1; dl=XE-X[j]; e0,e4=Fr('1e-16'),Fr('1e-13')
le('c0',A_(sum(V0[i]*(S0[i]+e0*x[i+1])**2*D[i] for i in range(j)))+A_(V0[j])*(A_(S0[j])+A_(e0)*XE)**2*dl,Fr('7e-16')**2); le('t0',A_(sum(V0[i]*D[i] for i in range(j)))+A_(V0[j])*dl,Fr('1.75')**2)
le('c4',A_(sum(V4[i]*(S4[i]+e4)**2*D[i] for i in range(j)))+A_(V4[j])*(A_(S4[j])+A_(e4))**2*dl,Fr('5e-9')**2); le('t4',A_(sum(V4[i]*D[i] for i in range(j)))+A_(V4[j])*dl,Fr(48000)**2)
by={}
for z in bad: by.setdefault(z[0],[]).append(z)
o=dict(sha=hashlib.sha256(open(T+'WITN3/out/c7G_table.json','rb').read()).hexdigest(),cells=n,lam=lam.str(20),overhang=ovm,ratio_S0=q0m,ratio_S4=q4m,room=room,nbad={k:len(z) for k,z in by.items()},bad={k:z[:6] for k,z in by.items()},sec=round(time.time()-t0)); json.dump(o,open(T+'R_WITN5/out/c7g.json','w'),indent=0,default=str); print(json.dumps(o,default=str))
