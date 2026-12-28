"""F3 S1 (Lean F3Ex/Adj.lean): W integrated in sigma = x+sigma_tip from sigma=32 exactly (the coefficients k,m,q are polynomials in sigma, so sigma_tip does not enter), then re-expanded at x=i/16.
Writes data/adj_A.pkl in the format of f3orig.py.  ws read from the Lean text."""
import sys,os,re,pickle,time; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); os.environ['INDEP_PROF']='prof_As.pkl'
from fractions import Fraction as Fr
import leanx,f3orig,adj; from leanx import strip_comments; from f3orig import advance,arb,ctx,fmpq,Q,LAMT,SCR,N,HX,S,sig
A=' '.join(strip_comments(open(leanx.ROOT+'F3Ex/Adj.lean',encoding='utf-8').read()).split()); m=re.findall(r'def wsD : E4 := !\[([^\]]*)\]',A); assert len(m)==1; ws=[]
for z in m[0].split(','): r=re.fullmatch(r'\s*(-?\d+) / 2 \^ (\d+)\s*',z); ws.append(Fr(int(r[1]),2**int(r[2])))
r=re.findall(r'def T0 : ℝ := (\d+) / (\d+)',' '.join(strip_comments(open(leanx.ROOT+'F3Def/Def.lean',encoding='utf-8').read()).split())); assert len(r)==1; T0=float(Fr(int(r[0][0]),int(r[0][1])))
t=time.time(); ctx.prec=700; ctx.cap=N+4; a0=arb(1)/2-Q(LAMT); h=arb(HX); XP=S.c; o=pickle.load(open(SCR+os.environ['INDEP_PROF'],'rb'))['spieces']; SP=[None]*552
for n,w in o.items(): SP[n]=[[arb(a,b) for a,b in v] for v in w]
lo=min(o); d=[Q(z) for z in ws]; ST={552:d}; S.c=SP
for n in range(551,lo-1,-1):
    d=advance(d,n,h,-h,a0); ST[n]=d
    if n%80==0: print('sigma',32-(552-n)/16,[float(z) for z in d],float(d[0].rad()),round(time.time()-t),flush=True)
x0=32-sig; r0=(-(((1+x0*x0).log()*2/3).exp())/4).exp(); keep=[]
x4=4      # x<4/16: sigma-node below the first full piece (n=8, sigma=-2); these four steps are made on the x pieces, each inside its own piece
for i in range(x4,548):
    s=arb(fmpq(i,16))+sig; n=min(551,int(float(s.mid())*16+40)); assert n>=lo; tb=s-32+arb(fmpq(552-n,16)); assert bool(tb>=0) and bool(tb<=h),(i,n,tb.str(10)); S.c=SP; e=advance(ST[n],n,arb(0),tb,a0)
    S.c=XP; _,w=advance(e,i,arb(0),h,a0,True); keep.append([z*r0 for z in w])
    if i==x4: d=e
for i in range(x4-1,-1,-1):
    d=advance(d,i,h,-h,a0); _,w=advance(d,i,arb(0),h,a0,True); keep.insert(0,[z*r0 for z in w])
d=[z*r0 for z in d]; assert len(keep)==548
F1=d[1]; F3=d[3]+d[1]; e=(arb(1)/4).exp(); F1=F1*e; F3=F3*e; print('F(0),F1,F3',(d[0]*e).str(30),F1.str(12),F3.str(12))
q=pickle.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1LINK/data/adj4.pkl','rb'))['pieces']; print('contains S1LINK adj4 at the nodes:',all(keep[i][j].overlaps(arb(*q[i][j])) for i in range(548) for j in range(4)))
st=lambda z:(z.mid().str(70,radius=False),float(z.rad().upper())*(1+1e-9)+float(abs(z).upper())*1e-68+1e-300)
ctx.prec=260; pickle.dump(dict(lam=LAMT,kind='step4',T0=T0,F1=st(F1),F3=st(F3),pieces=[[st(z) for z in w] for w in keep]),open(SCR+'adj_A.pkl','wb')); print('saved',round(time.time()-t))
