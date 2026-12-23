"""NumEIT (BU1 S) eiC (EIS/NumT.lean)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from bx import *
L=leanx.Lean().load('EIS/ConstS.lean','EIS/ConstT.lean','EIS/Const.lean'); C=mkE(L)['CWFlow.Hairclip.EIS.eiC']
R=Rep('eit' if len(sys.argv)<2 or 'eit.py' not in sys.argv[0] else 'eit_'+'_'.join(sys.argv[1:3]))
g_=ES.get
def sq2(a,b): return a**2+b**2
def ex():
    e={}
    for n in ('c','d010','d100','d200','d110','d300'):
        N='cC' if n=='c' else n+'C'; e[n]=atB(N); e[n+'_a']=atBa(N); e[n+'_b']=atBb(N)
    e['A0']=atB('A0C'); e['A1']=atB('A1C'); e['B0']=g_(nE+'B0C')(*S9,a5_); e['B1']=g_(nE+'B1C')(*S9,a5_)
    e['EA0']=sq2(g_(nE+'EAf')(a1_,q_,k_,U0_,u0_),g_(nE+'EBf')(a1_,ct_,k_,U0_,u0_))
    e['EA1']=sq2(g_(nE+'DEA')(a1_,a2_,k_,m_,p_,q_,U0_,U1_,u0_),g_(nE+'DEB')(a1_,a2_,k_,m_,ct_,st_,U0_,U1_,u0_))
    e['DQ0']=sq2(g_(nE+'dQf')(k_,q_,U0_),g_(nE+'dCf')(k_,ct_,U0_))
    e['DQ1']=sq2(g_(nE+'DdQ')(k_,m_,p_,q_,U0_,U1_),g_(nE+'DdC')(k_,m_,ct_,st_,U0_,U1_))
    e['kU']=k_*U0_
    return e
SQ=('EA0','EA1','DQ0','DQ1')
E26=[26]
def wIR(a,b): return Fr(1,1000),Fr(1,1000)
def wF(a,b): return (Fr(2,100) if float(Q(b).mid())<=26 else Fr(1,2)),Fr(2,100)
IRc=grid(Fr(41,4),Fr(65,4),1/16); ZAc=grid(Fr(65,4),Fr(137,4),1/16); ZBc=grid(Fr(137,4),60,1/8); Z1c=grid(Fr(65,4),57,1/16)
def main(sel=None):
    e=ex(); fs={}
    def fn(n):
        if n not in fs: fs[n]=gen([e[n]],SY,'eit_'+n)
        return fs[n]
    print('exprs ready',round(time.time()-R.t,1),flush=True)
    regs=(('IR',IRc,wIR,list(e)),('ZA',ZAc,wF,[n for n in e if n not in('A0','B0','EA1')]),('ZB',ZBc,wF,[n for n in e if n not in('A0','B0','EA1')]))
    fine={('ZB','B1'):grid(Fr(137,4),60,1/256)}
    for rg,cells,wb,ns in regs:
        for n in ns:
            if len(sys.argv)>1 and rg+'_'+n not in sys.argv[1:]: continue
            lit=Q(getattr(C,rg+'_'+n)); 
            if n in SQ:
                lo,hi=bsup(fn(n),cells,wb,lit*lit,both=False); lo=lo.max(arb(0)).sqrt(); hi=None if hi is None else hi.sqrt()
            else: lo,hi=bsup(fn(n),fine.get((rg,n),cells),wb,lit,maxn=600000)
            R.row('NumEIT.%s_%s'%(rg,n),lo,hi,lit)
if __name__=='__main__': main()
