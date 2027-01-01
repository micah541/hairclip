"""REDUX3 item 2: rows of NumEITS and FluxShellNumS in the squared form (a^2+b^2 <= l^2; hd_EA1: N_i = certified upper bound of a^2+b^2 on cell i).
NEG=1: l replaced by l/2 (hd_EA1: l*0.98)."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts')); sys.argv=sys.argv[:1]
import eit,eit2; from eit2 import *; from eit import SQ,IRc,ZAc,ZBc,wIR,wF
NEG=os.environ.get('NEG'); f2=Fr(1,2) if NEG else 1; R=Rep('sqrows'+('_neg' if NEG else '')); e=eit.ex(); C=eit.C
FS=mkE(leanx.Lean().load('Flux3/ShellNum.lean','Flux3/Defs.lean')); tE=FS['CWFlow.Hairclip.Flux3.FSL.t_EA1']
def row(nm,n,cells,wb,l,mx=600000):
    l=Q(l)*Q(f2); lo,hi=bsup(gen([e[n]],SY,'eit_'+n),cells,wb,l*l,both=False,maxn=mx); R.row(nm,lo,hi,l*l,note='a^2+b^2 against l^2')
for rg,cells,wb,ns in (('IR',IRc,wIR,SQ),('ZA',ZAc,wF,('EA0','DQ0','DQ1')),('ZB',ZBc,wF,('EA0','DQ0','DQ1'))):
    for n in ns: row('NumEITS.%s_%s'%(rg,n),n,cells,wb,getattr(C,rg+'_'+n))
row('FluxShellNumS.t_EA1','EA1',grid(57,60,1/32),lambda a,b:(Fr(1,2),Fr(2,100)),tE,20000)
Ph=Cum(lambda x:1/wW(x),Fr(65,4),57); f=gen([e['EA1']],SY,'eit_EA1'); I1=arb(0);I2=arb(0);top=arb(0); g98=Q(Fr(98,100)) if NEG else Q(1)
for a,b in grid(Fr(65,4),30,1/64)+grid(30,57,1/16):
    wb=wF(a,b); best=arb(0); am=Q(Fr(1,4000))
    for sa in (am,-am):
        for s0 in (Q(wb[0]),-Q(wb[0])):
            for s1 in (Q(wb[1]),-Q(wb[1])):
                for x_ in (arb(a.mid()),arb(b.mid())): best=best.max(abs(f(*inputs(x_,sa,s0,s1,False))[0]))
    top=top.max(best); tgt=arb((best*4).max(top/3000).upper())
    for _ in range(20):
        lo,hi=bsup(f,[(a,b)],lambda a,b:wb,tgt,both=False,maxn=3000)
        if hi is not None: break
        tgt=arb((tgt*2).upper())
    w=tint(lambda x:wW(x),a,b,8); N=arb(hi.upper()); assert bool(N>=0); I1+=N*w; I2+=N*w*arb(Ph(b).upper())
for c,l,I in (('h',C.hEA1,I1),('H',C.HEA1,I2)): l=Q(l)*g98; R.row('NumEITS.hd_EA1.'+c,None,I.upper(),l*l,status='PASS' if bool(I<=l*l) else 'UNDECIDED',note='sum over cells against l^2')
print('done',flush=True)
