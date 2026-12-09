from fractions import Fraction as F
L=lambda s:F(s)
s0=L('0.08'); d1c=L('0.007481'); d1f=L('0.0043727'); d0c=L('0.00227'); d0f=L('0.00093')
AXc=L('0.09308'); AX300=L('0.07357'); AX490=L('0.1228'); AX640=L('0.1596'); AX700=L('0.1743')
F0s=L('0.0675761'); R=F(145); DR=F(1,100000)
def ts(a,b): return (a+b)/(1-b*b/2-a*b)
cos=lambda A:1-A*A/2; sin=lambda A:A
def half(L_,A,d0): return L_*(cos(A)-(s0+d0)*sin(A))
h300=half(50,AX300,d0c); h380=half(50,AXc,d0c); h490=half(113,AX490,d0f)
r300=(300-h300,300+h300); r380=(380-h380,380+h380); r490=(490-h490,490+h490)
print('regions',[tuple(map(float,r)) for r in (r300,r380,r490)])
assert r300[0]<=253-DR and r300[0]<=252 and r300[1]>=340 and r380[0]<=340 and r380[1]>=420 and r490[0]<=420
Y490hi=r490[1]
sl300=ts(s0+d1c,AX300); sl380=ts(s0+d1c,AXc); sl490=ts(s0+d1f,AX490)
print('slopes',float(sl300),float(sl380),float(sl490))
seg=[(R+DR,253-DR,F0s),(253-DR,F(340),sl300),(F(340),F(420),sl380),(F(420),Y490hi,sl490)]
def sint(a,b,extra=None):
    segs=seg+([extra] if extra else []); tot=F(0); cov=[]
    for lo,hi,s in segs:
        l,h=max(lo,a),min(hi,b)
        if l<h: tot+=(h-l)*s; cov.append((l,h))
    cov.sort(); x=a
    for l,h in cov:
        assert l<=x; x=max(x,h)
    assert x>=b
    return tot
sq=lambda x: 1+x*x/2   # sqrt(1+x^2) <= 1 + x^2/2
# low-end: cells of 5, A = AXc envelope
Yq=R+1; worst=None
for k in range(16):
    ya,yb=F(300+5*k),F(305+5*k)
    A=AXc; sc=ts(s0+d1c,A)
    dH=sint(Yq,yb)+50*d0c*sq(sc)
    xi=-(ya-Yq)*cos(A)+dH*sin(A)
    worst=xi if worst is None else max(worst,xi)
print('low-end worst xi (AXc env)',float(worst), 'margin',float(-150-worst))
# single cell
A=AXc; sc=ts(s0+d1c,A)
C300=88+sint(252,340)*A; C380=80+sint(340,420)*A
print('C300',float(C300),'C380',float(C380))
w=None
for k in range(16):
    ya,yb=F(300+5*k),F(305+5*k)
    dH420=sint(ya,420)+50*d0c*sq(sc)
    C490=150-((420-yb)*cos(A)-dH420*A); w=C490 if w is None else max(w,C490)
print('C490 cells',float(w))
dH420=sint(300,420)+50*d0c*sq(sc); print('C490 one cell',float(150-((420-380)*cos(A)-dH420*A)))
base_hi=380+150+(d0c+L('0.75'))*50*AXc; print('base_hi',float(base_hi),float(Y490hi))
# far R1 cells with AX640 envelope
A=AX640; sF=ts(s0+d1f,A); hF=half(113,A,d0f)
print('hF',float(hF))
mx={}
y=F(490)
while y<640:
    ya,yb=y,min(y+5,F(640))
    assert yb-ya<=hF
    own=(yb-hF,yb,sF); assert yb-hF<=Y490hi
    cen=113*d0f*sq(sF)
    o={}
    o['Ylo']=ya-226-(d0f+L('0.5'))*113*A
    o['Ym113']=yb-113*cos(A)+(s0+d0f)*113*A
    o['F300']=226+((340-ya)*cos(A)+(sint(340,yb,own)+cen)*A)
    o['F380']=80+sint(340,420)*A
    o['F490']=(yb-420)-113+(sint(420,yb,own)+cen)*A
    for kk,v in o.items():
        if kk=='Ylo': mx[kk]=min(mx.get(kk,v),v)
        else: mx[kk]=max(mx.get(kk,v),v)
    y=yb
print({k:float(v) for k,v in mx.items()}, 'Y490hi',float(Y490hi))
Yside=640-145-s0*145*AX700; print('Yside',float(Yside))
hs=113*(cos(s0)-(s0+d0f)*s0); print('side',float(145-hs),float(145+hs))
