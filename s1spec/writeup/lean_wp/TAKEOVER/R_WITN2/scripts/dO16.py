"""[cert] TimeM.dO on [16, XT[e+1]] (the element that contains 16; XT has no knot at 16), all slabs, whole slab time: 7/2(k1^2-c)sg^2 + c x/2 (phW sg + x/8) sg + 9/50 sg^2 - 9/20 <= 0.
Uses the program's Taylor model of k1 on that element (slabc.std_element) and c_min, sup over the whole element."""
import sys; sys.argv=['x']; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2CERT/scripts')
from common import *
import slabc as SC
e0=max(e for e in range(41) if XT[e]<=16); xs=arb(16)+(arb(XT[e0+1])-16)*(arb(1)/2+arb(0,1)/2); sg=1+xs*xs/64; worst=None; TB=[arb(1)]+[arb(0,1)]*60
for i in range(2,181):
    B=base(i); st=st0()
    for e in range(e0+1): A=SC.std_element(B,e,st); st=nxt(A)
    k=arb(0)
    for m in range(8):
        g=arb_poly([F(2*m-7,8),F(1,8)]); k=k.max(fin(T.tsup(sum((p(g)*TB[n] for n,p in enumerate(A['kx'].P)),arb_poly([0])))).upper())
    c=fin(T.trange(B.c)); v=(F(7,2)*(k*k*(arb(1)/2+arb(0,1)/2)-c)*sg**2+c*xs/2*(-F(5,2)/xs*sg+xs/8)*sg+F(9,50)*sg**2-F(9,20)); fin(v)
    worst=v.upper() if worst is None else worst.max(v.upper())
    if i in(2,80,180): print(i,'sup|k1| on element',e0,k.str(6),'c',c.str(6),'value',v.str(6),flush=True)
print('element',XT[e0],XT[e0+1],'largest upper bound of dO, all 179 slabs:',worst.str(6),'ok',bool(worst<=0))
