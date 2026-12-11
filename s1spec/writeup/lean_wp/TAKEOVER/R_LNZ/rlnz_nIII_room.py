# independent: nIIIneed2_k = N2supR2_k - innerN(BhLit,k) (Lean defs), vs g_zone3 n_III (retune V37-39 upper, max with chain stored)
import json
from flint import arb, fmpq, ctx
from fractions import Fraction as F
ctx.prec=256
def A(s): f=F(s); return arb(fmpq(f.numerator,f.denominator))
import sys
bb,DL,ab=sys.argv[1:4]
p=A('5123/5000'); cU=A('816/625'); a1=A('3/20000')
cdU=cU*(A(bb)+A(DL)*a1+p*A(ab)*a1)/(p*(A('1/4')-A(ab)))
print('cdU',cdU.str(15), bool(cdU<A('1.46343e-8')))
c=(-arb(6)/5).exp(); wex=1/(c+1+c*A('16/81')); l1=(arb(3)/2).log()
Bh=[A('4.92217e-6'),A('5.64998e-4'),A('0.370787')]; N2=[A('0.071470672'),A('0.33014011'),A('5.0625491')]
P7=(arb(700).log()*p).exp()
r=json.load(open('/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/retune_run1.json'))
nz={x['id']:x for x in r['zone3_rows']}
for k,vid in enumerate(['V37','V38','V39']):
    inner=2*((2*Bh[k]/wex).sqrt()+p**k*cdU*P7*l1.sqrt())**2
    need=N2[k]-inner
    up=max(nz[vid]['upper'], float(arb(nz[vid]['stored']).upper()))
    nup=A(repr(up))*(1+A('1e-15'))
    print(k,'need',need.str(20),'g_zone3 nIII up',up,'room',(need-nup).str(6), bool(need>nup))
