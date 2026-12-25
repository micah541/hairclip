from importlib import util
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from gam0 import *
setprec(420); md=modes(); print(len(md),md[0],md[-1])
b=arb("-1.00245655773267901818046275034881").mid()
for it in range(5):
    t=time.time(); C,C1,co=closure(b,md,65536); print(it,C.str(5),C1.str(8),time.time()-t,flush=True); b=(b-C/C1).mid()
C,C1,co=closure(b,md,65536); m,e=b.man_exp(); print('C(mid)',C.str(5),'Cp',C1.str(10)); print(b.str(90,radius=False))
json.dump({'b2':[str(m),int(e)],'C':C.str(5),'C1':C1.str(12)},open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/b2.json','w'))
a=[f(abs(c)) for c in co]; print(['%.0e'%a[n] for n in range(0,len(a),300)],'%.1e'%a[-1])
