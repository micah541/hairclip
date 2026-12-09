from fractions import Fraction as F
import math
A=F('1.007667'); d3c=F('0.023915'); d3f=F('0.028771')
def pc(R,P,g3,Sm,K,Q): return A*A*(R*P*(F('0.004')+g3)+3*(F('0.08756')+Sm)*K*K*Q)
Kc=F('0.06993'); Kf=F('0.12999')
Rc,Rf=F('1.00192'),F('1.00178'); Smc,Smf=F('0.08754'),F('0.08441')
Pcf=F(50,113)*F('0.6652'); Pfc=F(113,50)*F('1.50334')
def Q(len_,L):
    # smallest 6-digit decimal >= sqrt(len/L)
    x=math.sqrt(len_/L); q=F(math.ceil(x*1e5),10**5)
    assert q*q>=F(len_,L); return q
nS=F('0.0589')
a=pc(Rc,1,d3c,Smc,Kc,Q(100,50)); b=pc(Rc,1,d3c,Smc,Kc,Q(85,50)); c=pc(Rf,Pcf,d3f,Smf,Kc,Q(115,50))
tot=nS**2+a*a+b*b+c*c
print('cone',float(a),float(b),float(c),math.sqrt(tot), tot<=F('0.07549')**2, Q(100,50),Q(85,50),Q(115,50))
a=pc(Rc,Pfc,d3c,Smc,Kf,Q(100,113)); b=pc(Rc,Pfc,d3c,Smc,Kf,Q(85,113)); c=pc(Rf,1,d3f,Smf,Kf,Q(232,113)); d=pc(Rf,1,d3f,Smf,Kf,Q(120,113))
tot=a*a+b*b+c*c+2*d*d
print('far',float(a),float(b),float(c),float(d),math.sqrt(tot), tot<=F('0.1662')**2, Q(100,113),Q(85,113),Q(232,113),Q(120,113))
print('K2', float(A*F('1.003835')*Kc), float(A*F('1.003835')*Kf))
