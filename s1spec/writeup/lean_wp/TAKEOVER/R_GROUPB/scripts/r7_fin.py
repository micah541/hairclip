import sys; sys.argv=['x','2']; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_GROUPB/scripts')
import r2_norms as N, json
from flint import arb,fmpq
D=N.data(180); l=sum((D.lc(r) for r in range(9)),arb(0)); lam=sum((D.gc(r) for r in range(9)),arb(0)).exp(); W=arb(fmpq(5,100000)); q=N.Q
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2CERT/out/'; T=json.load(open(O+'c6tip.json')); q1=arb(int(T['q0_times_2_80'][1]))/arb(2)**80+arb(2)**-32; lm=arb('6.49201905343e-5'); X1=arb(json.load(open(O+'c6ray.json'))['X1'])
print('finL',bool(377000<=q(51,50)*l),bool((1+W)*l<=370100),l.str(12),'finLam',bool(lam*(1+arb('1e-9'))<=lm),(lm/lam-1).str(5),'lam*L',bool(lm*q1<=arb('6.75e-5')),(arb('6.75e-5')/(lm*q1)).str(6),'X1',bool(X1<=(1-W)*l))
