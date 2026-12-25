import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from chain import *; from ricc import *
import pickle,cProfile,pstats
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
setprec(256); h,C=pickle.load(open(O+'C_48.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in C]; st,e=ends(C); K=52; M=1250
p=cProfile.Profile(); p.enable(); solve2(st,h,K,M,60,2); p.disable(); pstats.Stats(p).sort_stats('tottime').print_stats(14)
t=time.time(); S.N_arb(st); print('N_arb',time.time()-t); a=__import__('flint').arb_poly(st+st); t=time.time(); a*a; print('sq 2500',time.time()-t)
t=time.time(); fields(C,16384); print('fields',time.time()-t)
t=time.time(); R=rate(C,h,Q=4,Nb=16384,dl=(.01,.015,.015,.04,.03),log=print) ; print(time.time()-t)
t=time.time(); meanw2(C,arb(.3)); print('meanw2',time.time()-t)
