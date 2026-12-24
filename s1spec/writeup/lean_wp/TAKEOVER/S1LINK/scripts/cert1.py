"""Cert1 profile / slow-function groups: TipEncl, TipS, ArmEndS, ArmRampS, ArmCoreS, GS2Cells, GS2Sups, DProfFacts, DProfFactsC(-sigmaTip), agC/agS of NumModFF."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import *
import glob
SAF=['SA/'+os.path.basename(x) for x in glob.glob(leanx.ROOT+'SA/Const*.lean')]
R=Rep('cert1')
def sup_abs(fn,cells,lit):
    a=sup1(fn,cells,lit); b=sup1(lambda x:-fn(x),cells,lit)
    return a[0].max(b[0]),(None if None in (a[1],b[1]) else a[1].max(b[1]))
def ub(nm,fn,cells,lit,ab=False):
    lit=Q(lit); lo,hi=sup_abs(fn,cells,lit) if ab else sup1(fn,cells,lit); R.row(nm,lo,hi,lit)
def lb(nm,fn,cells,lit):
    lit=Q(lit); a=sup1(lambda x:-fn(x),cells,-lit); R.row(nm,None if a[1] is None else -a[1],-a[0],lit,sense='>=')
def sumabs(nm,terms,cells,lit,pre=None):
    """sup over x of sum c_i |f_i(x)| (c_i>=0): all sign patterns"""
    import itertools
    lit=Q(lit); lo=hi=None
    for sg in itertools.product((1,-1),repeat=len(terms)):
        def fn(x):
            s=0
            for g,(c,h) in zip(sg,terms): s=s+h(x)*(c*g)
            return s if pre is None else pre(x)*s
        r=sup1(fn,cells,lit); lo=r[0] if lo is None else lo.max(r[0])
        if r[1] is None: hi=None; break
        hi=r[1] if hi is None else hi.max(r[1])
    R.row(nm,lo,hi,lit)
def th(f,j):
    """(x d/dx)^j with the shift: argument is y"""
    for _ in range(j): f=(lambda g:(lambda y:y*D_(g)(y)))(f)
    return f
def main():
    ns=-sig
    R.row('TipEncl.lo',ns.lower(),ns.upper(),Fr(22490776505754,10**13),sense='>='); R.row('TipEncl.hi',ns.lower(),ns.upper(),Fr(22490776515195,10**13))
    t=S.theta(X0); R.row('TipS.turning_ge',t.lower(),t.upper(),Fr(34321,10**4),sense='>=')
    R.row('TipS.X0_le',X0.lower(),X0.upper(),Fr(102491,10**4)); R.row('TipS.X0_nonneg',X0.lower(),X0.upper(),0,sense='>=')
    R.row('TipS.k0_ge',S.k0.lower(),S.k0.upper(),Fr(15398,10**4),sense='>='); Dn=abs(S.p0); R.row('TipS.D_le',Dn.lower(),Dn.upper(),Fr(25009,10**4))
    v=rayGy(Q(60)); R.row('ArmEndS.rayY(Gamma 60)',v.lower(),v.upper(),57,sense='>='); v=abs(rayTh(Q(60))); R.row('ArmEndS.|rayH(T 60)|',v.lower(),v.upper(),Fr(1,10))
    g0=grid(0,15,1/16); g1=grid(15,60,1/16); g2=grid(28,60,1/16)
    ub('ArmRampS.rayY(Gamma)<=13.25 on [0,15]',rayGy,g0,Fr(1325,100)); lb('ArmRampS.rayY(T)>=0.99',rayTy,g1,Fr(99,100)); ub('ArmRampS.|rayH(T)|<=0.1',rayTh,g1,Fr(1,10),True)
    ub('ArmCoreS.|k|',k,g2,Fr(1,10**6),True); ub('ArmCoreS.|k_x|',m,g2,Fr(1,10**6),True); ub('ArmCoreS.|rayH(T)|',rayTh,g2,Fr(1,10**6),True)
    yS=Q(Fr(22490776515,10**10)); ub('ArmCoreS.|rayY(Gamma)-(x-yShift)|',lambda x:rayGy(x)-(x-yS),g2,Fr(1,1000),True)
    a=Q(Fr(1,4000)); sumabs('GS2Cells',[(Q(Fr(1,10**4)),lambda x:x*0+1),(a,psi3),(a*a,h2)],grid(0,8,1/32),Fr(540,10**6),pre=k)
    c1=grid(8,Fr(65,4),1/16); c2=grid(Fr(65,4),60,1/16); c3=grid(0,60,1/16)
    for nm,c,ls in (('[8,16.25]',c1,(Fr(5,1000),140,430)),('[16.25,60]',c2,(Fr(1,10**4),2400,32100))):
        for fnm,fn,l in zip(('|k|','|psi3|','|h2|'),(k,psi3,h2),ls): ub('GS2Sups.%s %s'%(fnm,nm),fn,c,l,True)
    ub("GS2Sups.|psi3'|",D_(psi3),c3,Fr(834,10),True); ub("GS2Sups.|h2'|",D_(h2),c3,1700,True)
    # DProfFacts
    L=leanx.Lean().load('Defs2Far.lean','DefsEnergy.lean',*SAF); EE=mkE(L); NS='CWFlow.Hairclip.Step3.SA.'
    al=Q(Fr(3,20000)); ws=Q(EE[NS+'ws19']); cU=Q(Fr(816,625)); pE=Fr(5123,5000)
    dR=EE[NS+'dRamp'];dC=EE[NS+'dCore'];dW=EE[NS+'dWram']
    for gnm,c in (('DProfFacts',Q(Fr(22490776515,10**10))),('DProfFactsC(-sigmaTip)',-sig)):
        P1=lambda y:D_(psi3)(y+c)-rpow(y,pE)*cU; P2=lambda y:D_(h2)(y+c)
        br=[Fr(17),Fr(20),Fr(23),Fr(26),Fr(28),Fr(121,4),Fr(153,4),57,60]
        def yg(a,b,h):
            """cells in y whose shifted images respect the breakpoints in x"""
            return [(u-c,v-c) for u,v in grid(a+c,b+c,h)]
        rc=yg(14-ws,28+ws,1/16); cc=yg(Q(28),Q(60),1/16)
        for reg,cells,ls in (('ramp',rc,dR),('core',cc,dC)):
            for j in range(4): sumabs('%s.%s[%d]'%(gnm,reg,j),[(al,th(P1,j)),(al*al,th(P2,j))],cells,ls[j])
        for j in range(4):
            Z=[arb(0)]*3
            for a_,b_ in rc:
                r=tint(lambda y:(lambda u,v,w:[w*u*u,w*u*v,w*v*v])(D_(P1,j)(y) if j else P1(y),D_(P2,j)(y) if j else P2(y),wW(y+c)),a_,b_); Z=[x+y for x,y in zip(Z,r)]
            v=al*al*Z[0]+2*al*al*al*abs(Z[1])+pw(al,4)*Z[2]; R.row('%s.wnorm[%d]'%(gnm,j),v.lower(),v.upper(),dW[j])
    AGL=Fr(L.d.get('x',0) or 0) if 0 else Fr('0.983055791092600994574013384408317506313323974609375')
    for nm,cells,e in (('NumModFF.agC',grid(0,xChi0,1/32),Fr(1,100)),('NumModFF.agS',grid(xChi0,xChi1,1/16),Fr(2,100))):
        sumabs(nm,[(Q(Fr(1,1000)),psi3),(Q(Fr(1,10**6)),h2),(Q(e),lambda x:x*0+1)],cells,1-AGL,pre=k)
if __name__=='__main__': main()
