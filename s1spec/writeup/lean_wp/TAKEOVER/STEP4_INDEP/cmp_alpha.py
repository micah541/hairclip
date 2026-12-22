# comparison only: certified constrained alpha (t9_h1_p*_coh_s180.json, point t_c) vs own alpha at equal lambda [float]
import json,glob,numpy as np
P='/home/claude/s1spec/step4/p2/out/'; lo,hi=json.load(open(P+'t1clock.json'))['lnlam']
M=sorted([o for o in json.load(open('out/frame_M2.json')) if o['k_tip']>9e3],key=lambda o:o['lam'])
L=np.log([o['lam'] for o in M]); Y=np.log([-o['alpha'] for o in M]); c=np.polyfit(L+9.62,Y,len(M)-1)
r=[]
for f in glob.glob(P+'t9_h1_p*_coh_s180.json'):
    d=json.load(open(f)); tc=d['tc'][0]; lam=np.exp((lo+hi)/2+(lo-hi)/2*tc)*np.mean(d['lam']); a=np.mean(d['alpha']); own=-np.exp(np.polyval(c,np.log(lam)+9.62)); r.append((tc,lam,a,own,own/a-1,d['Lambda']['sqrtLam_total'],d['Lambda']['A'],d['Lambda']['V0']))
for q in sorted(r): print('tc %+.4f lam %.8e alpha_cert %.12e own %.12e rel %.2e | cert sqrtLam<=%.3e A<=%.3e V0<=%.3e'%q)
