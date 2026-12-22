"""Convergence tables at fixed k_tip = K. [float]  t is interpolated with (t_hi,t_lo) relative to a row."""
import sys,json,os,numpy as np
from scipy.interpolate import KroghInterpolator as KI
from scipy.optimize import brentq
S='/home/claude/s1spec/step4_indep_scratch/'
KS=[3.,5.,10.,29.3528745453265,100.,1000.,1e4,2.32e4]
NM=['t','l','x_tip','x_far','k_far']
def at(tag,K):
    r=np.load(S+tag+'_rows.npy'); k=r[:,2]; i=np.where((k[:-1]<K)&(k[1:]>=K))[0][-1]; lo=max(0,min(i-3,len(r)-8)); R=r[lo:lo+8]; o=i-lo
    t=(R[:,0]-R[o,0])+(R[:,1]-R[o,1]); sc=t[o+1]-t[o]; x=t/sc
    q=KI(x,R[:,2]**-4*K**4); u=brentq(lambda u:float(q(u))-1,x[o]-1e-9,x[o+1]+1e-9,xtol=1e-15)
    j=slice(max(0,o-1),o+3); X=np.repeat(x[j],2)
    out=[R[o,0]+(R[o,1]+u*sc)]+[float(KI(X,np.ravel(np.c_[R[j,a],R[j,b]*sc]))(u)) for a,b in ((4,12),(5,13),(6,14))]+[float(KI(x,R[:,7])(u))]
    return np.array(out)
if __name__=='__main__':
    tags=[t for t in ('M0','M1','M2','M3','P9','M2x2','M3x2','T7','T7x2','T7x4','T5','T5x2','T5x4','T5x8') if os.path.exists(S+t+'.ok')]; D={t:np.array([at(t,K) for K in KS]) for t in tags}
    ref='M3x2' if 'M3x2' in D else 'M2'; res={}
    print('reference',ref)
    for a,K in enumerate(KS): print('K=%.10g'%K,dict(zip(NM,[repr(float(v)) for v in D[ref][a]])))
    for n,q in enumerate(NM):
        print('--',q,'difference to',ref,' columns K=',['%.4g'%K for K in KS])
        for t in tags: print('  %-5s'%t,' '.join('%9.1e'%v for v in (D[t]-D[ref])[:,n]))
    L=lambda a,b,c,r: np.log(np.abs((D[a]-D[b])/(D[b]-D[c])))/np.log(r)
    if all(t in D for t in ('T7','T7x2','T7x4','T5','T5x2','T5x4','T5x8')): print('observed time order (T7,x2,x4), rows K, cols',NM); print(np.round(L('T7','T7x2','T7x4',2),2))
    if all(t in D for t in ('T5','T5x2','T5x4','T5x8')):
        print('observed time order (T5,x2,x4) and (x2,x4,x8)'); print(np.round(L('T5','T5x2','T5x4',2),2)); print(np.round(L('T5x2','T5x4','T5x8',2),2))
    if all(t in D for t in ('M0','M1','M2')): print('observed space order (M0,M1,M2; h ratio 1.5)'); print(np.round(L('M0','M1','M2',1.5),2))
    json.dump({t:D[t].tolist() for t in tags}|{'K':KS,'names':NM},open('out/conv.json','w'),indent=1)
