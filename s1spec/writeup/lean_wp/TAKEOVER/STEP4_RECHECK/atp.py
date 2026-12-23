"""CERTIFIED (arb) own bound of sup kappa*e and A~+ = (1-J^-4)^+ on x>=16.25 for whole slabs: |e|<=1e-5 (x<=34.25), else |e|<=K Y+1.7 sqrtF0 (y^3/84+...)^(1/2) from |e(x)-e(x1)|<=(int 1/T0)^(1/2) sqrtF0, T0=28/Y_l^2>=28/y^2; |e'|<=b0."""
import sys; sys.path.insert(0,'.'); from outer import *
n=json.load(open(S4+'p2/t8se/constants/n3_b1.json'))['per_slab']; up=lambda v:float(v.upper()) if v.is_finite() else float('inf')
for sl in map(int,sys.argv[1:]):
    p=n[str(sl)]; W=Whole(sl); F0=arb(p['box']['sqrtF0'])*arb('1.7'); b0=arb('1.5e-3'); best=(0,0); NB=8
    for q_ in range(NB):
        B=W.at(arb(-1+(2*q_+1)/NB,1/NB))
        for e in B.els:
            xe=up(e.x+e.h)
            if xe<16.25: continue
            m=16 if float(e.x.mid())<60 else 48
            for i in range(m):
                xr=up(e.x+e.h*arb(i+1)/m); k=abs(e.ser((i+.5)/m,.5/m,1,2)[0]); eb=arb('1e-5') if xr<=34.25 else arb(891*1.7e-12+2e4*1.7e-12)+F0*(arb(xr)**3/84).sqrt(); v=up(k*eb)
                if v>best[0]: best=(v,xr)
    K=arb(best[0]); J2=(1+K)**2+b0**2; print(sl,'sup|kappa e| own %.6g at x~%.0f pinned %.6g; A+ own %.6g pinned %.6g'%(best[0],best[1],p['sup_ke'],up(1-1/J2**2),p['sup_Atp']),flush=True)
