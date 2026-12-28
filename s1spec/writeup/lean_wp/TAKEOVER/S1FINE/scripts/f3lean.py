"""F3 S1 of Lean (F3Ex/Adj.lean): definition and data parsed from the Lean text, W integrated from those data with the S1Facts enclosure of S1; no CAPD file is read.
Writes data/adj_lean.pkl and requires it to be byte-identical to data/adj4.pkl, the file used by every f3 row."""
import sys,os,re,json,hashlib; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); os.environ['INDEP_ADJ']='adj_lean.pkl'
from fractions import Fraction as Fr
import leanx,f3orig; from leanx import strip_comments; from base import Q,SCR,LAMT; used={}
def txt(f):
    b=open(leanx.ROOT+f,'rb').read(); used[f]=hashlib.sha256(b).hexdigest(); return ' '.join(strip_comments(b.decode()).split())
A=txt('F3Ex/Adj.lean'); F=txt('F3Def/Def.lean'); B=txt('F3Def/Bump.lean'); L=txt('SDDef/Data.lean'); X=txt('F3Ex/LinODE.lean')
def need(t,*s):
    for z in s: assert z in t,z
m=re.findall(r'def wsD : E4 := !\[([^\]]*)\]',A); assert len(m)==1; ws=[]
for z in m[0].split(','):
    r=re.fullmatch(r'\s*(-?\d+) / 2 \^ (\d+)\s*',z); ws.append(Fr(int(r[1]),2**int(r[2])))
assert len(ws)==4 and all(Fr(float(z))==z for z in ws)
r=re.findall(r'def slowLAMT : ℝ := \((-?\d+) / (\d+) : ℝ\)',L); assert len(r)==1; lam=Fr(int(r[0][0]),int(r[0][1])); assert Q(lam)==Q(LAMT)
r=re.findall(r'def T0 : ℝ := (\d+) / (\d+)',F); assert len(r)==1; T0=Fr(int(r[0][0]),int(r[0][1])); assert Fr(float(T0))==T0
need(A,'def cAdj (S : Shrinker) : Fin 4 → ℝ → ℝ := ![fun _ => 1 / 2 - SDDef.slowLAMT, fun x => S.k x * S.m x + S.q x / 4, fun x => -(S.k x) ^ 2, fun _ => 0]',
 'theorem Wadj_data (S : Shrinker) (j : Fin 4) : Wadj S S.xChi1 j = rho S.xChi1 * wsD j','HasDerivAt (Wadj S) (V (cAdj S) x (Wadj S x)) x',
 'def Fadj (S : Shrinker) (x : ℝ) : ℝ := Wadj S x 0 / rho x','def F3 (S : Shrinker) : ℝ → ℝ := F3Def.f3Of S (Fadj S)')
need(F,'def cF (S : Shrinker) : ℝ := (8 - S.sigmaTip) / T0','def LF (S : Shrinker) : ℝ := cF S * 4','def aOf (S : Shrinker) (F : ℝ → ℝ) : ℝ := cF S * deriv F 0',
 'def bOf (S : Shrinker) (F : ℝ → ℝ) : ℝ := cF S ^ 3 * iteratedDeriv 3 F 0 + cF S * deriv F 0 * 24 / 4 ^ 2','S.chi x * F x - aOf S F * eta1 (LF S) x - bOf S F * eta3 (LF S) x','def f3Of (S : Shrinker) (F : ℝ → ℝ) (x : ℝ) : ℝ := f3Half S F |x|')
need(B,'def bump (q : ℝ → ℝ) (L x : ℝ) : ℝ := q (x / L) * pp4 (1 - (x / L) ^ 2)','def eta1 (L : ℝ) : ℝ → ℝ := bump (fun u => 4 * u) L','def eta3 (L : ℝ) : ℝ → ℝ := bump (fun u => 32 / 3 * u ^ 3) L')
H=' '.join(txt(f) for f in ('Shrinker.lean', 'DefsCutoff.lean', 'DefsChart.lean', 'DefsEnergy.lean'))
need(X,'def V (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) : E4 := ![u 1, u 2, u 3, c 0 t * u 0 + c 1 t * u 1 + c 2 t * u 2 + c 3 t * u 3]'); need(B,'def pp4 (t : ℝ) : ℝ := (max 0 t) ^ 4')
need(H,'def xChi1 : ℝ := 32 - S.sigmaTip','def phi (x : ℝ) : ℝ := (1 + x ^ 2) ^ (2 / 3 : ℝ) / 4','def rho (x : ℝ) : ℝ := Real.exp (-phi x)')
print('ws',[str(z) for z in ws],'lamt',lam,'T0',T0)
f3orig.initdata=lambda:([float(z) for z in ws],float(T0),None,None)
f3orig.build(); h=lambda f:hashlib.sha256(open(SCR+f,'rb').read()).hexdigest(); a,b=h('adj_lean.pkl'),h('adj4.pkl'); print('adj_lean.pkl == adj4.pkl',a==b,a)
json.dump(dict(ws=[str(z) for z in ws],lamt=str(lam),T0=str(T0),lean=used,adj_lean=a,adj4=b,equal=a==b),open(D+'/../out/chain_f3lean.json','w'),indent=1); assert a==b
