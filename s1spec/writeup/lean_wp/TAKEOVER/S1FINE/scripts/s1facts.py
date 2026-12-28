"""Parser: the facts exported by S1Facts, read from the Lean sources (exact rationals). Any change of the text gives an assertion error."""
import re,os,json,hashlib
from fractions import Fraction as Fr
R='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/S1Ex/'
USED={}
def rd(f):
    b=open(R+f,'rb').read(); USED[f]=hashlib.sha256(b).hexdigest(); return b.decode()
def nc(s): return re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',s,flags=re.S))
NUM=r'([\d.]+(?:e-?\d+)?)'
def facts():
    M=nc(rd('Main.lean')); S=nc(rd('Sys.lean')); st=' '.join(M.split('structure S1Facts',1)[1].split('\nvariable',1)[0].split()); o={}
    def g(p):
        r=re.findall(p,st); assert len(r)==1,(p,r); return r[0]
    o['sig']=[-Fr(g(r'sig : \|S\.sigmaTip \+ '+NUM+r'\| ≤ '+NUM)[0]),Fr(g(r'sig : \|S\.sigmaTip \+ '+NUM+r'\| ≤ '+NUM)[1])]
    a=g(r' k0 : \|S\.k 0 - '+NUM+r'\| ≤ '+NUM); o['k0']=[Fr(a[0]),Fr(a[1])]
    a=g(r' p0 : \|S\.p 0 \+ '+NUM+r'\| ≤ '+NUM); o['p0']=[-Fr(a[0]),Fr(a[1])]
    g(r' m0 : S\.m 0 = 0 q0 : S\.q 0 = 0 (ode) :')
    g(r'ode : (∀ σ ∈ Ici S\.sigmaTip, HasDerivWithinAt \(prof S\) \(F \(prof S σ\)\) \(Ici S\.sigmaTip\) σ)')
    for i,n in enumerate('kmp'): o['h'+n]=Fr(g(r' h%s : ∀ σ, Sx ≤ σ → \|prof S σ %d\| ≤ '%(n,i)+NUM+r' \* Real\.exp \(-\(σ - Sx\)\)'))
    o['hq']=Fr(g(r' hq : ∀ σ, Sx ≤ σ → \|prof S σ 3 - σ\| ≤ '+NUM+r' \* Real\.exp \(-\(σ - Sx\)\)'))
    g(r'(tube : ∀ \(n : ℕ\) \(x : Piece\), PM\[n\]\? = some x → ∀ σ, S\.sigmaTip ≤ σ → σ ∈ Icc \(Sx - \(\(n : ℝ\) \+ 1\) / 4\) \(Sx - \(n : ℝ\) / 4\) → ∀ j, \|prof S σ j - Pv x\.1 \(8 \* \(Sx - σ\) - \(2 \* \(n : ℝ\) \+ 1\)\) j\| ≤ vR Data\.Ew4 j)')
    r=re.findall(r'def Sx : ℝ := (\d+) / (\d+)',S); assert len(r)==1; o['Sx']=Fr(int(r[0][0]),int(r[0][1]))
    assert 'def F (u : E4) : E4 := ![u 1, u 2 / 4, -(u 0 * u 3), 1 + u 0 * u 2]' in S
    assert '![S.k (σ - S.sigmaTip), S.m (σ - S.sigmaTip), S.p (σ - S.sigmaTip), S.q (σ - S.sigmaTip)]' in M
    assert 'theorem exists_S1 : ∃ S : Shrinker, S1Facts Tail.TailSet S := exists_S1_of_tail Tail.tailHyp' in nc(rd('Exists.lean'))
    # field `mem` + theorems tube_of_mem, abs_le_eb, Tube.bd, Tube.r, mu_cube (kernel): for sigma=4 mu^3>=Sx
    #   |k|<=HH en, |m|<=15/8 HH en, |p|<=4 mu 15/8 HH en, |q-sigma|<=vr en^2, en=exp(-(3mu^4-3(15/8)^4))
    g(r' (mem : ∃ ε ∈ Icc em ep, ∀ σ, Sx ≤ σ → \(ε, σ, prof S σ\) ∈ 𝒞)')
    A=nc(rd('TailAlg.lean')); C=nc(rd('TailCore.lean')); T=' '.join(nc(rd('TailTube.lean')).split()); W=' '.join(nc(rd('TailMain.lean')).split())
    for n in ('HH','vr'):
        r=re.findall(r'def %s : ℝ := (\d+) / 10 \^ (\d+)\n'%n,A); assert len(r)==1; o[n]=Fr(int(r[0][0]),10**int(r[0][1]))
    assert 'def en (μ : ℝ) : ℝ := Real.exp (-(3 * μ ^ 4 - 3 * (15 / 8) ^ 4))' in C
    for z in ('theorem bd (h : Tube ε μ u) (hμ : 15 / 8 ≤ μ) (hε : |ε| ≤ eb) : |u 0| ≤ HH * en μ ∧ |u 1| ≤ 15 / 8 * HH * en μ ∧ |u 2| ≤ 4 * μ * (15 / 8) * HH * en μ :=','r : |u 3 - 4 * μ ^ 3| ≤ vr * en μ ^ 2'): assert z in T,z
    for z in ('def mu (σ : ℝ) : ℝ := (σ / 4) ^ (1 / 3 : ℝ)','def TailSet : Set (ℝ × ℝ × E4) := {x | Tube x.1 (max (15 / 8) (mu x.2.1)) x.2.2}','theorem tube_of_mem {ε σ : ℝ} {u : E4} (hσ : Sx ≤ σ) : (ε, σ, u) ∈ TailSet ↔ Tube ε (mu σ) u :=',
              'theorem mu_cube {σ : ℝ} (h : 0 ≤ σ) : 4 * mu σ ^ 3 = σ','theorem abs_le_eb {ε : ℝ} (h : ε ∈ Icc em ep) : |ε| ≤ eb'): assert z in W,z
    return o
def tube():
    """the 115 pieces (4 integer coefficient lists each, scale 2^150) and the radii Ew4/2^150, from the Lean data files"""
    P=[]; ints=lambda s:[int(z) for z in s.split(',')]
    for c in range(4):
        T=rd('DataM%d.lean'%c); D={int(n):[ints(z) for z in re.findall(r'\[([^\]]*)\]',b)] for n,b in re.findall(r'def pM(\d+) : Piece :=\s*\(⟨(.*?)⟩,',T,re.S)}
        L=re.findall(r'def PM%d : List Piece :=\s*\[(.*?)\]'%c,T,re.S); assert len(L)==1
        for z in L[0].split(','): P.append(D[int(z.strip()[2:])])
        if c==3: e=re.findall(r'def Ew4 : V4 := ⟨([^⟩]*)⟩',T); assert len(e)==1; E=[Fr(z,2**150) for z in ints(e[0])]
    assert 'def PM : List Piece := PM0 ++ (PM1 ++ (PM2 ++ PM3))' in rd('Cert.lean') and len(P)==115 and all(len(p)==4 for p in P)
    return P,E
if __name__=='__main__':
    o=facts(); P,E=tube(); print({k:str(v) if not isinstance(v,list) else [str(z) for z in v] for k,v in o.items()}); print('radii',[float(e) for e in E])
    J=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../S1EX_L/out/cert_trunc.json'))); print('Lean data = cert_trunc.json:',J['Pm']==P,[Fr(z,2**150) for z in J['Ww'][-1][-1]]==E)
