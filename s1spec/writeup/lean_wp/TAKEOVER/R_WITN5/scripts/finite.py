"""Probe: LamG.foot replaced by an explicit clause: |UJ_j(s; tan(thP(X s)-thS s), q1 thP1(X s), q1^2 thP2(X s), V s) - q2 psi3^(j) - q2^2 h2^(j)| <= W0' on the cell, all q in the cube; |x-X|<=sx moved into the box P' = P + DL.
Prints max W'/W and the resulting room of the lam clause (G enlarged by 1 %, not recomputed on the larger box)."""
s=open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5/scripts/tipg.py').read()
i=s.index("    for i in range(4):\n        if (i<2 and inE)")
new='''    def ex(x,V_,pr,NN,si):
        t=CH.ths(c,x)+arb.pi()/2-pr[4]; t=t.sin()/t.cos(); f_=UJ(pr[0],pr[1],pr[2],t,CH.ths(c,x,1)*QB[1],CH.ths(c,x,2)*(QB[1]*QB[1]),V_); ps=[f(arb_series([si,1],NN+4)) for f in (sb.psi3,sb.h2)]
        return [f_[j]-dj(ps[0],j,NN)*QB[2]-dj(ps[1],j,NN)*(QB[2]*QB[2]) for j in range(4)]
    eA,eI=ex(Xm,Vm,prof[0],M,mA),ex(XI,VI,prof[1],M+1,I)
    for j in range(4):
        w1=supP(eA[j],eI[j],aA-mA,bA-mA,r); wn=w1+Q(101,100)*sum((A_(Gv[j][q])*(A_(Pv[q])+DL[q]) for q in range(4)),arb(0)); ra=float((wn/A_(W[j])).upper()); WR[j]=max(WR[j],(ra,c)); WZ[j]=max(WZ[j],(float((w1/A_(W0[j])).upper()),c))
'''
s=s[:i]+new+s[i:]; s=s.replace("CH=Chain(","WR=[(0,0)]*4; WZ=[(0,0)]*4; CH=Chain(",1).replace('R_WITN5/out/tipg','R_WITN5/tmp/finrun')
s+="\nprint('W/W',WR,'W0new/W0',WZ,'lam room',room['lam'],'new lam room >=',room['lam'][0]/max(x[0] for x in WR)**2)\n"
exec(compile(s,'finite','exec'))
