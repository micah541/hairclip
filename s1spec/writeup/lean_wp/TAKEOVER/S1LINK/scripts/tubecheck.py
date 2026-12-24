"""refined profile (prof_sf1.pkl) against the exported Lean tube at all nodes sigma<=Sx, and against k0,p0,sigmaTip,tail bounds; then one coefficient of the tube is changed and the check must fail"""
import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); D=os.path.dirname(os.path.abspath(__file__))
import base,s1facts; from base import *
F=s1facts.facts(); P,E=s1facts.tube(); q_=lambda z:arb(fmpq(z.numerator,z.denominator)); Sx,HH,vr=[q_(F[n]) for n in ('Sx','HH','vr')]
def test(P):
    bad=[]; mx=[0]*4; n=0
    for i in range(0,64*16*4):
        x=arb(fmpq(i,64)); s=x+sig
        if not bool(s<=Sx): break
        n+=1; pc=int(float(((Sx-s)*4).mid())); t=8*(Sx-s)-(2*pc+1)
        for j,f in enumerate((k,m,p,q)):
            v=arb(0)
            for c in reversed(P[pc][j]): v=v*t+arb(c)
            r=float((abs(f(x)-v/arb(2)**150)/q_(E[j])).upper()); mx[j]=max(mx[j],r)
            if r>1: bad.append((i,pc,j,r))
    return n,mx,bad
def tails(pr):
    """per component: largest upper end of |value|/bound and largest lower end (a lower end > 1 would be a real violation)"""
    op=ctx.prec; ctx.prec=pr; S.cache.clear(); o=[]
    for x in range(29,63):
        s=arb(x)+sig; mu=(s/4).root(3); e=(-(3*mu**4-3*(arb(15)/8)**4)).exp(); o.append([abs(k(arb(x)))/(HH*e),abs(m(arb(x)))/(HH*e*15/8),abs(p(arb(x)))/(4*mu*HH*e*15/8)]+([abs(q(arb(x))-s)/(vr*e*e)] if x<46 else [arb(0)]))
    ctx.prec=op; S.cache.clear(); return [max(float(r[j].upper()) for r in o) for j in range(4)],[max(float(r[j].lower()) for r in o) for j in range(4)]
a=test(P); print('points',a[0],'max distance/radius (k,m,p,q)',a[1],'outside',len(a[2])); print('default precision',ctx.prec,tails(ctx.prec)); t=tails(700); print('700 bits: value/tail bound (k,m,p; x=29..62), q-sigma (x=29..45): upper ends, lower ends',t)
P[40][0][0]+=2*int(E[0]*2**150)+10**35; b=test(P); print('perturbed tube: outside',b[2][:3])
json.dump(dict(points=a[0],dist=a[1],outside=len(a[2]),tail_ratio=t,perturbed_outside=len(b[2]),k0_in=bool(abs(S.k0-q_(F['k0'][0]))<=q_(F['k0'][1])),p0_in=bool(abs(S.p0-q_(F['p0'][0]))<=q_(F['p0'][1])),sig_in=bool(abs(sig-q_(F['sig'][0]))<=q_(F['sig'][1]))),open(D+'/../out/tubecheck.json','w'))
assert not a[2] and b[2] and max(t[0])<=1
