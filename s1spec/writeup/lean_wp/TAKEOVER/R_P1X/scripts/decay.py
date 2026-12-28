# [float] spectral decay of the stored checkpoints: digits per 100 modes, M needed for |c_n| n^4-weighted < target
import json,math,sys
from flint import arb
CK='/home/claude/s1spec/step4/t3/p1/ckpt/'
print('nan test', arb('nan').abs_upper(), max(0.,float('nan')))
for i in (0,1,2,3,4,6,8,10,16,24,32,40,47,56,64,72,80,88,90,92,94,95,96):
    j=json.load(open(CK+f'slab_{i:05d}.json')); lg=[(math.log10(abs(int(m)))+int(e)*math.log10(2)) if int(m) else -99 for m,e in j['xbar']]
    M=len(lg); env=lambda n:max(lg[max(0,n-15):n+15]) if n<M else -99
    pts=[n for n in (50,100,150,200,300,400,500,600,800,1000,1500,2000,2500,3000) if n<=M]
    print(i,'tau %.3e'%j['tau'],'K~%.0f'%(j['history'][i-1]['theta_end'] if i else 48),{n:round(env(n-15),1) for n in pts})
