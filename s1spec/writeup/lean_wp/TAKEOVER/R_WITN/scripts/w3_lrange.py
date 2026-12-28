"""[cert] l1 (printed, 9 digits) against sup l over the slab for all slabs: the claim l1/l_upper <= 1 + 1e-8 used by c4n (not tested there); and |the + pi| own values at 3 s are in w2."""
import sys,json
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,H+'P2CERT/scripts'); sys.argv=['x']
import common, lean_link
from flint import arb, arb_poly, fmpq, ctx
C1={d['slab']:d for d in map(json.loads,open(H+'P2CERT/out/c1_run1.jsonl'))}; sA=arb(982986695892350)/arb(2)**50; w=(0,0); inc=True
for i in range(2,181):
    D=lean_link.lean_data(common.base(i)); p=arb_poly([D.lc(r) for r in range(9)]); d=p.derivative(); lo=sA if i==2 else arb(-1)
    # monotone: derivative > 0 on [lo,1] by cells -> sup = l(1), inf = l(lo)
    n=32; mono=all(bool(d(arb_poly([lo+(1-lo)*(2*k+1)/(2*n),1]))(arb(0,1)*((1-lo)/(2*n)).upper())>0) for k in range(n)); inc&=mono
    q=lambda s:arb(fmpq(*map(int,__import__('fractions').Fraction(s).as_integer_ratio()))); l0,l1=q(C1[i]['l'][0]),q(C1[i]['l'][1]); assert l0<=p(lo) and p(arb(1))<=l1,i
    w=max(w,(float((l1/p(arb(1))).upper())-1,i))
print('l increasing on every slab',inc,'max l1/l(1)-1',w)
