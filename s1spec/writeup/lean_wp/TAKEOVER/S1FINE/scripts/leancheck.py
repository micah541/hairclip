"""Link python <-> Lean text: PM, PP, Wf, Rad, T0, DD, DT, em, ep, the ansatz coefficients and al, zt, vr, HH, Sx used by proffine.py are the numbers of the Lean files; the statement `Fine` is the expected text."""
import sys,os,re,json; D_=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D_); from fractions import Fraction as Fr
import s1facts; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,T+'S1EX/scripts'); sys.argv=['x']; import tailgate
c=json.load(open(T+'S1EX_L/out/cert_trunc.json')); G=json.load(open(D_+'/../out/fine_cert.json')); I=lambda s:[int(z) for z in s.split(',')]; o={}
P,_=s1facts.tube(); o['PM']=P==c['Pm']; Q=[]
for n in range(4):
    X=s1facts.rd('DataP%d.lean'%n); D={int(a):[I(z) for z in re.findall(r'\[([^\]]*)\]',b)] for a,b in re.findall(r'def pP(\d+) : Piece :=\s*\(⟨(.*?)⟩,',X,re.S)}; L=re.findall(r'def PP%d : List Piece :=\s*\[(.*?)\]'%n,X,re.S); assert len(L)==1; Q+=[D[int(z.strip()[2:])] for z in L[0].split(',')]
o['PP']=Q==c['Pp'] and 'def PP : List Piece := PP0 ++ (PP1 ++ (PP2 ++ PP3))' in s1facts.rd('Cert.lean')
R=s1facts.R; s1facts.R=R.replace('S1Ex','S1Fine'); X=s1facts.nc(s1facts.rd('Data.lean')); v=lambda s:[I(z) for z in re.findall(r'⟨([^⟩]*)⟩',s)]
W=[]
for n in range(5): W+=v(re.findall(r'def Wf%d : List \(List V4\) := \[(.*?)\n\n'%n,X,re.S)[0])
o['Wf']=[W[i:i+4] for i in range(0,460,4)]==G['Ws'] and 'def Wf : List (List V4) := Wf0 ++ (Wf1 ++ (Wf2 ++ (Wf3 ++ (Wf4))))' in X; o['Rad']=v(re.findall(r'def Rad : List V4 := \[(.*?)\n\n',X,re.S)[0])==G['rad']; o['E0']=v(re.findall(r'def E0 : V4 := (.*)',X)[0])==[G['E0']]
i=lambda n:int(re.findall(r'def %s : Int := (-?\d+)'%n,X)[0]); o['T0,DD,DT']=i('T0')==G['T0'] and [str(i('DD')),str(2**40)]==G['dd'] and [str(i('DT')),str(2**100)]==G['dt'] and 2*G['D0']==2**G['KD']
F=' '.join(s1facts.nc(s1facts.rd('Final.lean')).split())
for z in ('|S.sigmaTip - (Sx - (229 + (T0 : ℝ) / 2 ^ 80) / 8)| ≤ (DT : ℝ) / 2 ^ 103','|prof S σ j - (Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j + Pv y.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j) / 2| ≤ vR Q j','tail : ∃ ε : ℝ, |ε - (S1Ex.em + ep) / 2| ≤ (DD : ℝ) / 2 ^ 40 * (ep - S1Ex.em) ∧ ∀ σ, Sx ≤ σ → (ε, σ, prof S σ) ∈ TailSet','theorem S1_fine : Fine S1 := fine_of_facts S1_facts'): assert z in F,z
o['statement']=True; s1facts.R=R; S=s1facts.nc(s1facts.rd('Sys.lean')); A=s1facts.nc(s1facts.rd('TailAlg.lean')); N=s1facts.nc(s1facts.rd('TailAnsatz.lean'))
o['em,ep']=all(Fr(*map(int,re.findall(r'def %s : ℝ := (\d+) / (\d+)'%n,S)[0]))==Fr(int(c[n][0]),int(c[n][1])) for n in ('em','ep'))
o['al,zt,vr,HH']=all('def %s : ℝ := %d / 10 ^ %d'%z in A for z in (('zt',809411,44),('al',64753,44),('vr',92013,38),('HH',156407,22)))
a=tailgate.ans(22); o['ansatz']=all([Fr(z.replace('(','').replace(')','').replace(' ','')) for z in re.findall(r'def a%d : List ℚ := \[(.*?)\]'%j,N,re.S)[0].split(',')]==[Fr(b[j]) for b in a] for j in range(3))
K=' '.join(s1facts.nc(s1facts.rd('TailCore.lean')).split())+' '+' '.join(s1facts.nc(s1facts.rd('TailTube.lean')).split()); print(o); assert all(o.values()); json.dump(dict(checks=o,files=s1facts.USED),open(D_+'/../out/leancheck.json','w')); print('ALL OK')
