"""Modulated switch energies by the triangle inequality. |mu^|<=R=mbar sqrt3 A_raw/(1-q), q<=1e-3 (own crude check below). A<=A_raw+sqrt3 R; B<=B_raw+Gamma2E R; V0<=V0_raw+Gamma0 R; V2<=V2_raw+Gamma2 R; sqrt F_j<=sqrt F_raw+gam_j R. Factor 1.001 for the quadratic terms (all <1e-9 relative)."""
import sys; sys.path.insert(0,'.'); import json; src=open('gam.py').read().split("if __name__=='__main__'")[0]; exec(src)
D='/home/claude/s1spec/step4_recheck_scratch/'; r=json.load(open(D+'sw_raw.json')); P=json.load(open(S4+'p2/out/switch_s2.json')); C=json.load(open(S4+'t7/constants.json'))['slabs']['2']; I=P['ift']
g=C['farg']; TC=arb((982986695892350,-50)); W_=Whole(2); GG=gam(2,arb(TC.mid(),1/64.),W_); f=arb('1.001')
R=f*arb(C['C3']['mbar'])*arb(3).sqrt()*arb(r['A'])/(1-arb('1e-3')); print('R own',up(R),'pinned beta',I['beta'])
nr=I['gmin']; gj=[up(sum((GG[j,i]/arb(nr[i])**2 for i in range(3)),arb(0)).sqrt()) for j in range(4)]
# V~ = cp+bn - k'' + r: add the k'' part by own cells
B=W_.at(arb(TC.mid(),1/64.)); K=[arb(0)]*4
for E in B.els:
    xe=up(E.x+E.h)
    if xe<16.24: continue
    m=max(4,int(up(E.h)/.1)) if float(E.x.mid())<60 else 24
    for i in range(m):
        c=E.ser((i+.5)/m,.5/m,1,8); y=up(E.x+E.h*(i+1)/m)-2.24907; yl=max(14.,float((E.x+E.h*i/m).lower())-2.2491)
        if y<14: continue
        fc=1
        for j in range(4):
            n=j+3; v=c[n].abs_upper()/E.h.abs_lower()**n
            for q in range(1,n+1): v=v*q
            K[j]+=E.h.abs_upper()/m*(28*arb(1.2831)/yl**2 if j==0 else 28*arb(y)**(2*j-2))*v*v
kj=[up(v.sqrt())/nr[2] for v in K]; print('gam_j',gj,'k-part',kj)
a=dict(A=r['A']+up(arb(3).sqrt()*R),B=r['B']+up(R*arb(g['sqrt_lmax_G2E'])),V0=r['V0']+up(R*arb(g['sqrt_lmax_G0'])),V2=r['V2']+up(R*arb(g['sqrt_lmax_G2'])))
F=[(r['F'][j]**.5+up(R)*(gj[j]+kj[j]))**2*(1+1e-9) for j in range(4)]; Y=(a['A']**2+1e-5*a['B']**2+.036*(a['V0']**2+3e-5*a['V2']**2))**.5
print('modulated own',a,'Y',Y,'F',F); print('pinned',{k:P['modulated'][k] for k in('A','B','V0','V2')},P['modulated'].get('Y_raw'),P['modulated']['F_raw'],'| inputs used 6.21e-13, [4e-23,3e-22,5e-19,3.4e-15]'); print('shifts own',[up(R/v) for v in nr],'pinned',I['mu1'],I['mu2'],I['s'],'max |M^-1 dM| pinned q',I['q'])
