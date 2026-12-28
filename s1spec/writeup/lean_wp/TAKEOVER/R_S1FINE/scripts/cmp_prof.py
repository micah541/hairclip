"""prof_A.pkl (S1FINE) and base.py functions against own.py and against the S1LINK Newton profile prof_sf1.pkl (radius 1e-105)"""
import sys,os,pickle; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'R_S1FINE/scripts')
import own; from own import *
A=lambda t:arb(*t)
d=pickle.load(open(T+'S1FINE/data/prof_A.pkl','rb')); o=pickle.load(open(T+'S1LINK/data/prof_sf1.pkl','rb')); ctx.prec=500
print('NT',len(d['pieces'][0][0]),len(o['pieces'][0][0]),'pieces',len(d['pieces']))
bad=sum(1 for p in d['pieces'] for c in p for z in c if not A(z).is_finite()); print('non-finite coefficients',bad)
print('sig',A(d['sig']).str(25),own.SIG.contains(A(o['sig'])),A(d['sig']).contains(A(o['sig'])),'thinf',A(d['thinf']).str(25),A(d['thinf']).contains(A(o['thinf'])),own.THINF.contains(A(o['thinf'])))
ev=lambda c,t:arb_poly([A(z) for z in c])(t)
h=arb(1)/16; mis=[0,0,0]; mr=[0]*4; rel=[0]*4; mids=[]
for i in range(1280):
    for t in (arb(0),h/3,h*2/3,h):
        x=arb(fmpq(i,16))+t; O=[ev(o['pieces'][i][j],t) for j in range(4)]; P=[ev(d['pieces'][i][j],t) for j in range(4)]
        for j in range(4):
            mis[0]+=not P[j].contains(O[j]) ; mr[j]=max(mr[j],float(P[j].rad())); rel[j]=max(rel[j],float((P[j].rad()/abs(O[j]).lower()).upper())) if float(abs(O[j]))>0 and i>0 else rel[j]
        try: W=prof(x+own.SIG)
        except AssertionError: continue
        if i==0 and t==0: continue
        for j in range(4): mis[1]+=not W[j].contains(O[j]); mis[2]+=not W[j].overlaps(P[j])
print('containment failures: prof_A vs Newton, own vs Newton, own vs prof_A overlap',mis); print('max abs radius',mr,'max rel radius',rel)
# q-sigma in the tail: true deviation vs vr en^2 with the Newton profile
r=[]
so=A(o['sig'])
for i in range(29*16,46*16,8):
    s=arb(fmpq(i,16))+so; mu=(s/4).root(3); e=(-(3*mu**4-3*(arb(15)/8)**4)).exp(); r.append(float((abs(A(o['pieces'][i][3][0])-s)/(Q(vr)*e*e)).upper()))
print('true |q-sigma|/(vr en^2), x=29..46: max',max(r))
m=[float((abs(A(d['pieces'][i][3][0]).mid()-(arb(fmpq(i,16))+A(d['sig']).mid()))/ (Q(vr)*((-(3*((arb(fmpq(i,16))+so)/4).root(3)**4-3*(arb(15)/8)**4))*2).exp())).upper()) for i in range(29*16,46*16,8)]; print('midpoint of prof_A q minus midpoint sigma, same units (0 = built from the bound)',max(m[:200]))
# base.py: psi_ang, qdev, rayDev against Newton profile
os.environ['INDEP_PROF']='prof_A.pkl'; os.environ['INDEP_ADJ']='adj_A.pkl'; sys.path.insert(0,T+'R_S1FINE/tmp/re/scripts'); ctx.prec=200
import base
op=ctx.prec; ctx.prec=500
c0=[[A(z) for z in p[0]] for p in o['pieces']]; tail=arb(0,1e-70)   # int_80^inf k ~ exp(-3 (80/4)^(4/3)) : use Newton's own thinf instead
th=[arb(0)]
for c in c0:
    s=arb(0)
    for j in range(len(c)-1,-1,-1): s=(s+c[j]/(j+1))*h
    th.append(th[-1]+s)
ti=A(o['thinf']); f=0; w=[0,0,0]; n=0; ctx.prec=op
import random; random.seed(3)
for q_ in range(1500):
    i=random.randrange(0,60*16) if q_%3 else random.randrange(120,136); t=arb(fmpq(random.randrange(0,1000),16000)); x=arb(fmpq(i,16))+t; rad=random.choice([0,0,1e-6,1e-3])
    if float(t)<rad or float(h-t)<rad: rad=0
    X=x+arb(0,rad); ctx.prec=500; s=arb(0)
    for j in range(len(c0[i])-1,-1,-1): s=(s+c0[i][j]/(j+1))*t
    a=th[i]+s-ti; kk,pp,qq=[ev(o['pieces'][i][j],t) for j in (0,2,3)]; si=x+so; tr=(a,qq-si,qq*a.cos()-pp*a.sin()-si); ctx.prec=200
    if i<8*16+1 and False: pass
    got=(base.psi_ang(X),base.qdev(X),base.rayDev(X)); sr=base.psi_ang(base.ser(X,3)); n+=1
    for z,(g,u) in enumerate(zip(got,tr)):
        if not g.overlaps(u) or (float(u.rad())<float(g.rad()) and not g.contains(arb(u.mid()))): f+=1; print('MISS',z,float(x),rad,g,u) if f<10 else 0
        if rad==0: w[z]=max(w[z],float(g.rad()))
    if not sr[0].contains(got[0].mid()) or not sr[1].contains(arb(kk.mid())): f+=1; print('series miss',float(x))
print('psi_ang,qdev,rayDev: points',n,'misses',f,'max radius at points',w)
