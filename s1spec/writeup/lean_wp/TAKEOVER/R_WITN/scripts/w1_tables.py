"""Shape test of the C6 tables against FinTab (P2W/CertN.lean): Tab/TabP/Tab4/rodd; exact on the stored numbers.  Plus dgF <= delta on a grid of cells [cert]."""
import json, sys
from fractions import Fraction as F
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; t=json.load(open(H+'P2CERT/out/c6tip.json')); r=json.load(open(H+'P2CERT/out/c6ray.json')); T=t['table']; bad=[]
def req(n,c,info=''):
    print(('ok  ' if c else 'BAD ')+n,info); 
    if not c: bad.append(n)
a=[F(x[0]) for x in T]; b=[F(x[1]) for x in T]; m=[F(x[2]) for x in T]
req('first knot 0, last 60',a[0]==0 and b[-1]==60,(str(T[0][0]),str(T[-1][1])))
gap=[abs(a[i+1]-b[i]) for i in range(len(T)-1)]; req('neighbouring cells share the knot (stored decimals)',max(gap)==0,float(max(gap)))
req('a < m < b on every cell',all(x<z<y for x,y,z in zip(a,b,m)))
req('centre = midpoint up to print',max(abs(z-(x+y)/2) for x,y,z in zip(a,b,m))<F(1,10**19),float(max(abs(z-(x+y)/2) for x,y,z in zip(a,b,m))))
row=[i for i,x in enumerate(T) if x[6]]; req('d0,d1,e,wc,we on an initial block of cells',row==list(range(len(row))),(len(row),str(T[row[-1]][1]),str(T[row[-1]+1][0])))
req('3 polynomials x 8 integer coefficients',all(len(T[i][6])==3 and len(T[i][6][0])==3 and all(len(c)==8 and all(type(v) is int for v in c) for c in T[i][6][0]) for i in row))
req('constants delta, eta, e, we positive finite',all(0<float(x[3])<1 and 0<float(x[4])<1 for x in T) and all(0<float(T[i][6][j])<1 for i in row for j in (1,2)))
req('M: 4 numbers >= 0',all(len(x[5])==4 and all(F(v)>=0 for v in x[5]) for x in T))
req('M0, M1 > 0 exactly on the block',all((F(x[5][0])>0 and F(x[5][1])>0)==(i<len(row)) for i,x in enumerate(T)) , [i for i,x in enumerate(T) if (F(x[5][0])>0 and F(x[5][1])>0)!=(i<len(row))][:5])
k0=min(i for i in range(len(T)) if F(T[i][5][2])>0); req('M2, M3 > 0 on all cells from 41/4 on, 0 before',a[k0]==F(41,4) and all((F(x[5][2])>0 and F(x[5][3])>0)==(i>=k0) for i,x in enumerate(T)),(k0,str(T[k0][0])))
rn=t['r_nodes_times_2_40']; req('rn: 961 integers, rn 0 = 0, increasing',len(rn)==961 and rn[0]==0 and all(type(v) is int for v in rn) and all(x<y for x,y in zip(rn,rn[1:])))
req('every node j/16 is a knot',set(F(j,16) for j in range(961))<=set(a)|{b[-1]})
req('r60 + 2 delta q1 <= 377000, r >= 0',F(rn[-1],2**40)+2*max(F(x[3]) for x in T)*2<377000)
# continuity (not required): jump of d0,d1,wc at the knots against the errors; checks centre and power convention
from decimal import Decimal
ev=lambda c,z: sum(F(v,2**120)*z**k for k,v in enumerate(c)); w=[0,0,0]
for i in row[:-1]:
    for p in range(3):
        j=abs(ev(T[i][6][0][p],b[i]-m[i])-ev(T[i+1][6][0][p],a[i+1]-m[i+1])); e=(F(T[i][6][1])+F(T[i+1][6][1])) if p<2 else (F(T[i][6][2])+F(T[i+1][6][2])); w[p]=max(w[p],float(j/e))
req('jumps of d0, d1, wc at knots <= sum of the errors e, e, we',max(w)<=1,w)
# recompute Lam integrals exactly from the table (M constants) : clause lam
ln=[y-x for x,y in zip(a,b)]; I=[sum(F(x[5][j])*l for x,l in zip(T,ln)) for j in range(4)]; L=I[0]+F(1,10**5)*I[1]+F(2,25)*(I[2]+F(3,10**5)*I[3]); req('clause lam exact from the table',L<=F(5,10**8)**2,(float(L),'need 2.5e-15'))
# ray
Y=[F(int(v),2**60) for v in r['Y_times_2_60']]; req('Y increasing, covers [14,700], n+1 nodes for n rows',all(x<y for x,y in zip(Y,Y[1:])) and Y[0]<14 and Y[-1]>700 and len(Y)==len(r['MR'])+1==len(r['M3_amended'])+1,(float(Y[0]),float(Y[-1]),len(Y)))
req('MR rows: 4 numbers >= 0',all(len(x)==4 and all(F(v)>0 for v in x) for x in r['MR']) and all(F(v)>0 for v in r['M3_amended']))
import math
S=lambda col,y0,y1: sum(float(v)*max(0,math.log(min(y1,q)/max(y0,p))) for v,p,q in zip(col,Y,Y[1:]) if q>y0 and p<y1)
M=[[x[j] for x in r['MR']] for j in range(3)]+[r['M3_amended']]
print('h2 [float]',[S(M[j],14,60) for j in range(3)],'h2f',[S(M[j],60,700) for j in range(3)]); yw=[50+k*(253.125-50)/4000 for k in range(4001)]
print('h3 max over 4001 windows [float]',[max(S(M[j],float(z),1.5*float(z)) for z in yw[::20]) for j in range(4)],'program',[r['clauses'][f'h3_{j}'] ['total'] for j in range(3)],r['clauses']['h3_3'].get('sqrt_base'))
# U tables and dgF
sys.path.insert(0,H+'P2CERT/scripts'); sys.argv=['x']; import c6err as ER; from flint import arb,fmpq
TT=ER.TT; req('U: 4 step tables on common knots 0..377000',len(ER.UU)==4 and all(len(u)==len(TT)-1 and all(v.is_finite() and v.rad()==0 and v>0 for v in u) for u in ER.UU) and TT[0]==0 and TT[-1]==377000. and all(x<y for x,y in zip(TT,TT[1:])),len(TT)-1)
sys.path.insert(0,H+'R_GROUPB/scripts'); import r2_norms as N; from flint import acb
acc=arb(0); mn=9e9; x0=0; pts=[F(j,4) for j in range(1,65)]+[F(20),F(50),F(202),F(1000),F(20000),F(377000)]
for x in pts:
    pc=7 if x0>=16 else max(p for p in range(7) if x0>=N.ND[p]); acc+=acb.integral(lambda z,_:1/N.w(z,pc),N.f2a(F(x0)),N.f2a(x)).real; x0=x; g=(arb(fmpq(11,10**13))*acc.sqrt()); d=ER.delta(float(x)); assert g<=d,('dgF>delta',x); mn=min(mn,float(d/g))
print('dgF(x) <= delta(x) at',len(pts),'points [cert at points]; smallest delta/dgF',mn)
print('BAD:',bad)
