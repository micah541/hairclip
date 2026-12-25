import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from ricc import *
import pickle
setprec(320); i=int(sys.argv[1]); h,Ci=pickle.load(open(f'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/C_{i}.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in Ci]
kw=eval('dict('+(sys.argv[2] if len(sys.argv)>2 else '')+')')
print(sum(m for _,m,*_ in rate(C,h,log=lambda s:print(s,flush=True),**kw))*h/kw.get('Q',16),rss())
