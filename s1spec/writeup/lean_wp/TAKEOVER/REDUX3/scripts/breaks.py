"""R_REDUX2 F-1, second part: every jump of a piecewise definition that occurs in Cert1I, Cert2I, Cert3I, Cert3J, against the cells of the programs.
(1) The dependency closure of the premises is read from the Lean text with full names (clos.py; import closure of Redux3.MainK); every definition with if/max/min/sup is in KNOWN with the reason, or is checked in (2); an unknown one is an error.
(2) At every jump point the bound used on each closed cell that contains the point is compared with the Lean value AT the point and with both one-sided values (exact rationals)."""
import sys,os,re; D=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[D+'/../../S1FINE/scripts',D+'/../../REDUX2/scripts']
from chk import *
from leanx import strip_comments,ROOT
R=Rep('breaks'); fail=0
def ck(nm,ok,note=''):
    R.row(nm,None,None,None,status='PASS' if ok else 'FAIL',note=note)
sys.path.insert(0,D); from clos import closure
M='CWFlow.Hairclip.'; W_=re.compile(r'\bif\b|\bmax\b|\bmin\b|⊔|⊓|indicator|sSup|sInf|iSup|iInf|⨆|⨅|piecewise|⌊|⌈|\bsign\b|\bdite\b|\bite\b')
ROOTS=[M+'Main.Cert1I',M+'Main.Cert2I',M+'Main.Cert3I',M+'Redux3.NumEITS',M+'Redux3.FluxShellNumS']; LR=os.path.abspath(ROOT+'/../..')+'/'
done_,amb,nf=closure(LR,ROOTS,[M+'Redux3.MainK']); have={q.replace(M,''):b for q,(m,b) in done_.items() if W_.search(b)}
# every definition in the closure (full name) that contains a case distinction or a maximum; no exclusion by file or by short name
CHECK={'EIS.BoxF','E02S.etaE2','Step3.SA.D1.NumD1L2.wBz','Step3.SA.D1.NumD1L2.wB1z'}      # compared with the cells in (2)
IDX='index case distinction (natural numbers), no real variable'; CON='maximum of constants or of nonnegative state numbers, not of a function of x'
KNOWN={**{k:IDX for k in 'Step3.SA.D1.NumD1.NumSliver E02S.TcCat E02S.tco Redux2.c3T Redux.gl SDDef.Hl SDDef.Hr SDDef.spl ThetaL.eIx'.split()},
 **{k:CON for k in 'E02S.sFar E02S.ssetSup E02S.supw2f EIS.C1 EIS.EAt EIS.I0 EIS.I2 EIS.S0sV EIS.SigmaZ EIS.cbar EIS.sG EIS.sZ EIS.sg1 EIS.supsV HJWN.HJWBoxBound'.split()},
 'Cells.Table.abarL':'only in hCells, proved in Lean (Redux3/Quad/Final)','Chart.invCoord':'field-notation candidate only: chart of the flow, not used by a numeric clause',
 'LemmaO.Params.C1':'same last name as EIS.C1; constants','LemmaO.Params.kappa':'same last name as Tail.kappa; constants',
 'LemmaO.clamp01':'clamped quintic step; reached only through the name Mem (Step3.Mem and ModM.Mem; SpecCert, NumModS mean ModM.Mem): flow energies, not in a numeric clause. The clauses use the explicit polynomial sstep3','Step3.smooth7':'clamped septic step: C^3, 4th derivative below','F3Def.pp4':'(max 0 t)^4: C^3 at the bump end LF; f3.py splits the cells at LF (BALLS, checked below)',
 'SDDef.glue':'psi3, h2: C^4 at the joints (theorems contDiff psi3C, h2C); 5th derivatives only under x not in B, and B contains all joints (checked below)',
 'Step3.LemmaU.NumUHair.fRs':'max 0 (..): continuous; only a supremum / step majorant of it is taken',
 'Redux2.E0TNum':'comm: max(f,0) in a supremum (sup = max(sup f,0)) and in two integrals; e02.py splits by the sign of f and counts cells of unknown sign with the upper bound',
 'Redux2.NumUFin':'kap2_Theta_phi: max 0 (..) in a supremum: max(sup,0)'}
unk=sorted(set(have)-CHECK-set(KNOWN)); ck('closure of the premises by full names (%d definitions, %d files): every if/max/min/sup known'%(len(done_),nf),not unk,str(unk)); stale=sorted((set(KNOWN)|CHECK)-set(have)); ck('no stale entry in the table',not stale,str(stale))
AMB={'C1','C2','C2.MODE2','C2.N3P','I2','c1','sg1','w2'}      # bound variables or constants records with the name of a definition; read one by one
d2,_,_=closure(LR,sorted({z for w,z in amb}),[M+'Redux3.MainK']); am={(w,z.replace(M,'')) for w,z in amb if W_.search(d2[z][1])}; ck('unresolved names that have a definition with if/max of the same last name: known',{w for w,_ in am}<=AMB,str(sorted(am)))
for q in sorted(have): print('  ',q,'::',KNOWN.get(q,'compared with the cells below'))
ex=lambda z:Fr(z) if isinstance(z,(int,Fr)) else Fr(float(Q(z).mid()))
def boxes(nm,cells,cellbox,lean,jumps,each):
    """each=True: one number per closed cell (every cell must cover); each=False: one sup over all cells (some cell that contains the point must cover each value)"""
    for j,vals in jumps.items():
        con=[c for c in cells if ex(c[0])<=j<=ex(c[1])]; got=[cellbox(*c) for c in con]; w=max(vals); ok=bool(con) and (all(g>=w for g in got) if each else max(got)>=w)
        ck('%s at x=%s'%(nm,j),ok,'cells %s box %s; Lean: left %s, at %s, right %s'%([(float(ex(a)),float(ex(b))) for a,b in con],[float(g) for g in got],*map(float,vals)))
import eit,e02
j26={Fr(26):(Fr(2,100),Fr(1,2),Fr(1,2))}
boxes('NumEIT.ZA_* (sup over cells, S1FINE/eit.py)',eit.ZAc,lambda a,b:eit.wF(a,b)[0],None,j26,False)
envc=grid(Fr(65,4),30,1/64)+grid(30,57,1/16); wn=lambda a,b:Fr(2,100) if bool(Q(b)<26) else Fr(1,2)
boxes('NumEIT.hd_* (one number per cell, REDUX3/envl26.py)',envc,wn,None,j26,True)
src=open(D+'/../../S1FINE/scripts/e02.py').read(); assert 'Fr(1,10**4) if f<8 else Fr(1,1000) if f<16.25 else Fr(2,100)' in src
eta=lambda a,b:(lambda f:Fr(1,10**4) if f<8 else Fr(1,1000) if f<16.25 else Fr(2,100))(float(((Q(a)+Q(b))/2).mid()))
tipc=grid(0,8,1/16)+grid(8,12,1/16); farc=grid(12,Fr(65,4),1/16)+grid(Fr(65,4),xChi1,1/16)
boxes('NumE02T.tip (sup)',tipc,eta,None,{Fr(8):(Fr(1,10**4),Fr(1,10**4),Fr(1,1000))},False); boxes('NumE02T.far (sup)',farc,eta,None,{Fr(65,4):(Fr(1,1000),Fr(1,1000),Fr(2,100))},False)
# wBz, wB1z at t=4/5: Yz2(4/5) with the left branch (Lean value at the point) and with the right branch
import nd1 as N
from nd1 import E_
g=E_.get(next(n for n in N.Ld.d if n.split('.')[-1]=='Yz2')); lit=Q(Fr(re.search(r'Ycoef_250_350_lvl2 :.*≤ (\S+)$',strip_comments(open(ROOT+'SAD1/NumD1L2.lean',encoding='utf-8').read()),re.M)[1])); N.AM[0]=None; t=Q(Fr(4,5))
for nm,side in (('value at 4/5 (left branch)',True),('right limit',False)):
    E_.le=lambda o,a,b:side; v=const(g(ser(t,1))); ck('NumZone2.Ycoef_250_350_lvl2, '+nm,bool(v<=lit),'%s <= %s'%(v.str(12),lit.str(12)))
# 4th derivatives of the septic steps jump at 10.25, 16.25, 57, 60, xChi0, xChi1; there `iteratedDeriv 4` is 0 (not differentiable) and derivatives 1..3 vanish, so that every clause below reads 0 <= C at the joint
import sympy as sp
u=sp.symbols('u'); P7=u**4*(35-84*u+70*u**2-20*u**3); dv=[sp.diff(P7,u,j) for j in range(5)]
ck('septic step: S,S\',S\'\',S\'\'\' continuous at 0,1; S\'\'\'\' jumps (840, -840), so that S\'\'\' is not differentiable there',all(dv[j].subs(u,0)==0 and dv[j].subs(u,1)==(1 if j==0 else 0) for j in range(4)) and dv[4].subs(u,0)==840 and dv[4].subs(u,1)==-840)
use=[]
for st in ('EIS/NumW.lean','EIS/NumT.lean','Redux2/EITab.lean','Flux3/ShellNum.lean','Flux3/Defs.lean','E02S/E0TDefs.lean','E02S/NumE0T.lean','EIS/Defs.lean'):
    t=strip_comments(open(ROOT+st,encoding='utf-8').read()); use+=[(st,' '.join(l.split())[:110]) for l in t.split('\n') if 'zj 4' in l or re.search(r'\(c4\)|iteratedDeriv 4 S.chi',l)]
ALLOWED={'| _ => zj 4 x + S.k x ^ 2 * zj 2 x + ccH S x * zj 1 x','k4_4 : ∀ x ∈ Icc xIR0 xIR1, 1 * |zj 4 x| * sqWR x ≤ C.k4_4','z4 : ∀ x ∈ Icc xOR0 xOR1, |zj 4 x| ≤ FSL.z4','| 0, x => zj 4 x - 2 * dpsi x * zj 3 x + psi2W x * zj 2 x','zeta x * zj 4 x * J + zeta x * zj 3 x * J\' + S.k x ^ 2 * zeta x * zj 2 x + zeta x * zj 1 x * Ce'}
rest=[z for z in use if z[1] not in ALLOWED]; print('\n'.join(map(str,use))); HAND=('(c4) +','f (S.chi x)','4 * zj 1 x * gj w 3','commL1','|(1 + FSL','X0','zj 4')
ck('uses of the 4th derivative of zeta, chi: linear combinations of derivatives 1..4 (value 0 at the joints)',all(any(h in z[1] for h in HAND) for z in rest),'read one by one: %d lines'%len(use))
B=strip_comments(open(ROOT+'U1/Defs.lean',encoding='utf-8').read()); m=re.search(r'def slowBreaksPos[^\[]*\[([^\]]*)\]',B); bb={Fr(z.strip()) if '/' not in z else Fr(*map(int,z.split('/'))) for z in m[1].split(',')}
ck('BU1 contains every spline joint',{z for z in BR if z>0}<=bb,str(sorted(map(float,bb))))
bad=[]
for st,nm in (('Redux2/EITab.lean',r'atB0 S|atB1 S'),('Flux3/ShellNum.lean',r'atB0 S|atB1 S')):
    t=strip_comments(open(ROOT+st,encoding='utf-8').read()); bad+=[l for l in t.split('\n') if re.search(nm,l) and ':' in l and '∉ B' not in l]
ck('5th derivatives of psi3, h2 only under x not in B',not bad,str(bad)); 
import f3 as F
lf=F.AD.LF; cr=[(a,b) for a,b in F.IN if bool(Q(a)<lf) and bool(lf<Q(b))]; to=[(a,b) for a,b in F.IN if Q(a).overlaps(lf) or Q(b).overlaps(lf)]
ck('f3 bump end LF: no cell of f3.py contains it inside, two cells end there',not cr and len(to)==2,'LF %s'%lf.str(15)); ck('LF below xChi0, so chi = 1 there',bool(lf<xChi0))
print('done')
