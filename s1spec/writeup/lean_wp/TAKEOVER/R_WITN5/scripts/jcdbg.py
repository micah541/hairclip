import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5/scripts/')
from chain import *
import lb; print(lb.__file__)
F=json.load(open(T+'WITN3/out/c6tipG_table.json')); 
for pr in (192,320):
    B=Base(180,arb(1),pr); ctx.prec=pr
    for k in (4,48,1004):
        m,h=[A_(P(F['P.%d.%s'%(k,a)])) for a in 'mh']; ca=arb_poly([A_(P(F['P.%d.c.%d'%(k,i)])) for i in range(12)]); e=B.el(m)
        pb=B.I[e](arb_poly([(m-B.x[e])/B.h[e],h/B.h[e]]))*B.h[e]+(B.th0[e]-arb.pi()/2); d=(pb-ca).coeffs(); print(pr,k,e,'eps',F['P.%d.eps.0'%k],[v.str(4) for v in d], 'th0rad',B.th0[e].rad().str(3),'xrad',B.x[e].rad().str(3),float(B.x[e]),float(B.h[e]))
