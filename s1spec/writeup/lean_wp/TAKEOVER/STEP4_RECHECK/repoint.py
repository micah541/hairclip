"""diagnosis of far.py 're' (j=3): exact tc point(s), refined ramp cells.  args: slab"""
import sys;sys.path.insert(0,'.');exec(open('far.py').read().split("\nif __name__")[0])
sl=int(sys.argv[1]); W=Whole(sl); PJ=PC[sl]['lev']['3']
def rr(tc,hw,dx):
    B=W.at(arb(tc,hw)); xa=14+SX; xb=22+SX; Fa=FF_(xa); pe=[0]*4; Ir=[arb(0)]*4; at=0
    for e,ua,ub in cellsof(B,float(xa.mid()),float(xb.mid()),lambda x:dx):
        C=Cell(B.els[e],B,ua,ub); C.el=B.els[e]; C.e=e; x0,h=B.els[e].x,B.els[e].h; x=x0+h*(C.um+C.r*arb(0,1)); y=x-SX; ks,b2,c0,be=base(C,RAJ); ln=h*(ub-ua); Wi=ipw(1+x*x,2); eh=KE+msq((FF_(x0+h*(C.um+C.r))-Fa)/MUE_)
        for j in range(4):
            eta,Tt,Z=ramp(y,2*j-2); T=[eta*z for z in Tt]; pr=abs(P_(j,-1,T,be,b2,c0)); v=up(pr*Wi)
            if v>pe[j]: pe[j]=v; at=float(y.mid()) if j==3 else at
            Ir[j]+=ln*pr*eh*eh
    return [up((arb(p)*I).sqrt()) for p,I in zip(pe,Ir)],pe[3],up(Ir[3]),at
sca=T6R[sl]['scalars']; RAJ=(arb(0,10*sca['sup_A_end']+1e-13),RJ(sl))
for tc,hw,dx in [(-1,0,.02),(-1,0,.005),(-1,0,.002),(0,0,.005),(1,0,.005),(-1+1/64,1/64,.005)]:
    r=rr(tc,hw,dx); print(sl,tc,hw,dx,[round(a/PC[sl]['lev'][str(j)]['re'],4) for j,a in enumerate(r[0])],r[1:],'pinned',PJ['re'],flush=True)
