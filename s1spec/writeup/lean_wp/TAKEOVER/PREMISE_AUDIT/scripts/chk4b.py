exec(open("chk4.py").read().rsplit("if __name__==",1)[0])
def leanAz(x):
    k,m,p,q,th=pv(x); d=dpsi(x,5); P1,P2,P3=[dj(d,i) for i in range(3)]; z=[zj(x,i) for i in range(5)]
    G1=(-P1**3*z[0]*z[1]+3*P1**2*z[0]*z[2]+3*P1**2*z[1]**2+3*P1*P2*z[0]*z[1]-3*P1*z[0]*z[3]-9*P1*z[1]*z[2]-3*P2*z[0]*z[2]-3*P2*z[1]**2-P3*z[0]*z[1]+z[0]*z[4]+4*z[1]*z[3]+3*z[2]**2)
    G2=P1**2*z[0]*z[2]-2*P1*z[0]*z[3]-2*P1*z[1]*z[2]-P2*z[0]*z[2]+z[0]*z[4]+2*z[1]*z[3]+z[2]**2
    G3=-P1*z[0]*z[3]+z[0]*z[4]+z[1]*z[3]
    K=k*(-P1*k*z[0]*z[1]+k*z[0]*z[2]+k*z[1]**2+2*m*z[0]*z[1])
    return (-2*G1+3*G2-2*G3+z[0]*z[4]-K+z[0]*(k**2*z[2]+(7*k*m+q/4)*z[1]))*sqwr(x)**2
for x in ('11','12','13','14','15','16'): print(x,float(leanAz(arb(x))))
go('AF (Lean closed form)',leanAz,IR0,IR1,L['AF'],n=201)
st=[XC0,XC0+1,XC0+2,XC1]
def ca(x):
    c=chi(x,6); P_=dphi(x,5); k,m,p,q,th=pv(x); v=CO['comA'](*[dj(c,i) for i in range(5)],*[dj(P_,i) for i in range(4)],k,m,p,q); return v
xs=[XC0+3*arb(i)/300 for i in range(301)]; v=[ca(x.mid()) for x in xs]; rts=[]
for i in range(1,300):
    if (v[i]>0)!=(v[i+1]>0):
        a,b=xs[i].mid(),xs[i+1].mid()
        for _ in range(50):
            c=((a+b)/2).mid()
            if (ca(c)>0)==(ca(a)>0): a=c
            else: b=c
        rts.append(a)
print([float(r) for r in rts]); bb=ref([XC0]+rts+[XC1],6)
pos=lambda v:v if v>0 else arb(0)
rec('IA',quad(lambda x:pos(ca(x))*rho(x,1)[0],bb,10),C2['IA']); rec('SA',2*quad(lambda x:pos(ca(x))*rho(x,1)[0]*PhiHs(x),bb,8),C2['SA'])
