"""Z5c exact pre-check (Fractions): Lean-route far piece lengths and covering numbers.
All quantities in hand-off ray units (lambda1). Bounds are those the Lean proof will use:
 Re q >= 1 - A^2/2, |Im q| <= A (A = AX640 on far centres [490,640]), |h_x| <= 1/4 (HypA),
 |h| <= 56.606/113 (Glue.eta_far, whole base), |h(+-1)| <= 0.08 + 0.00093 (member_h_le, own C0 dev)."""
import json, resource, sys
from fractions import Fraction as Fr
resource.setrlimit(resource.RLIMIT_AS, (800*2**20, 800*2**20))
F=lambda s: Fr(s)
AX300,AX490,AX640,AXcone=F('0.07357'),F('0.1228'),F('0.1596'),F('0.09308')
d0c,d0f=F('0.00227'),F('0.00093')
lenF300,lenF380,lenFown,lenFside=100,85,232,120
H=F('56.606')/113
A=AX640; ca=1-A*A/2
rate=113*(ca-A/4)      # psi increment per unit x (lower bound)
RATE=F(107)            # Lean literal
hf1=F('0.08')+d0f
checks=[]
def chk(name,ok,val):
    checks.append(dict(name=name,ok=bool(ok),val=str(float(val)) if not isinstance(val,str) else val)); 
chk('rate>=107',rate>=RATE,rate)
mpsi2=226+113*H*A   # -psi(-2) <= this (s=1); same for psi(2)
y300max=340+mpsi2    # piece300 nonempty => y_F <= this
chk('P300: len(yF=490) <= 100', 113*(340-490+mpsi2)/RATE<=lenF300, 113*(340-490+mpsi2)/RATE)
chk('P380 <= 85',113*80/RATE<=lenF380,113*80/RATE)
psi1=113*(-ca+hf1*A)   # psi(-1) <= this (s=1)
chk('P490: len(yF=640) <= 120',113*(640-420+psi1)/RATE<=lenFside,113*(640-420+psi1)/RATE)
chk('own 226 <= 232',226<=lenFown,226); chk('side 113 <= 120',113<=lenFside,113)
def regHalf(L,a,d0): return L*((1-a*a/2)-(F('0.08')+d0)*a)
h300,h380,h490=regHalf(50,AX300,d0c),regHalf(50,AXcone,d0c),regHalf(113,AX490,d0f)
chk('base lower end >= 300-h300 (also >252)',490-mpsi2>=300-h300 and 490-mpsi2>252,490-mpsi2)
chk('cut 340 <= 300+h300',340<=300+h300,300+h300)
chk('380 region [340,420]',380-h380<=340 and 420<=380+h380,h380)
chk('Phi(-1) <= 490+h490',640+psi1<=490+h490,640+psi1)
chk('420 >= 490-h490',420>=490-h490,490-h490)
# chart common points
chk('c300 y0=370 member', 70*(1+AX300/2)<=75, 70*(1+AX300/2))
chk('c300 y0=370 base (yF<=y300max)', (y300max-370)*(1+A/2)<226, (y300max-370)*(1+A/2))
chk('c380 y0=440 member', 60*(1+AXcone/2)<=75, 60*(1+AXcone/2))
chk('c380 y0=440 base', 200*(1+A/2)<226 and 50*(1+A/2)<226, 200*(1+A/2))
chk('f490 y0=yF member', 150*(1+AX490/2)<=F('169.5'), 150*(1+AX490/2))
chk('gap vs cone', (F('56.606')+F('0.08')*2*113)*F('0.16')<75, (F('56.606')+F('0.08')*2*113)*F('0.16'))
chk('gap vs far', (F('56.606')+F('0.08')*2*113)*F('0.16')<F('56.5'), 56.5)
# side cover with E = C axis, a = 0.08
rs=regHalf(113,F('0.08'),d0f)
chk('side cover [113,226]',145-rs<=113 and 226<=145+rs,rs)
chk('own region |xi|<=113 (a=0)',regHalf(113,0,d0f)==113,113)
# diameter argument
chk('diam 145^2(1+0.08^2) < 150^2',145**2*(1+F('0.0064'))<150**2,145**2*(1+F('0.0064')))
# curvature/angle drift (memberCase)
devC=(F('0.007481'),F('0.03956'));devF=(F('0.0043727'),F('0.038095'))
dA=max(devC[0],devF[0])+F('1.6e-5')
dKf=max(devF[1],F(113)/50*devC[1])+F(113)/50*F('8e-5')
DeltaC,DeltaF=F('3.73e-4'),F('1.53e-4')
chk('Delta_c',d0c*F('0.16')/F('0.9742')<=DeltaC,DeltaC); chk('Delta_f',d0f*F('0.16')/F('0.9742')<=DeltaF,DeltaF)
chk('dA cone',devC[0]+F('0.03')*DeltaC<=dA,dA); chk('dA far',devF[0]+F('0.04')*DeltaF<=dA,dA)
chk('dK cone (sqrt Delta_c<=0.02)',F(113)/50*(devC[1]+F('0.004')*F('0.02'))<=dKf,dKf)
chk('dK far (sqrt Delta_f<=0.0124)',devF[1]+F('0.004')*F('0.0124')<=dKf,dKf)
chk('sqrt bounds',F('0.02')**2>=DeltaC and F('0.0124')**2>=DeltaF,'ok')
out=dict(script='z5c_pre.py',n=len(checks),fail=[c['name'] for c in checks if not c['ok']],checks=checks,
 notes=dict(rate=str(float(rate)),P300=str(float(113*(340-490+mpsi2)/RATE)),P490=str(float(113*(640-420+psi1)/RATE))))
json.dump(out,open('z5c_pre.json','w'),indent=1)
print(len(checks),'checks; fail:',out['fail']); [print(c) for c in checks]
