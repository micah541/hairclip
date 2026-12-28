"""[float] length margin of the real run: sum over pilot slabs of dm*h, dm=Lam^2 A(2w+Lam^2 A)/pi with A from the worst-case chain of chain_sim (growth 64, 2 sub-slabs) , Lam=12 T0"""
import json,glob,numpy as np
i=json.load(open('out/pilot/init.json')); q=lambda a:int(a[0])/int(a[1]); L=q(i['L96_hi_q']); wd=float((int(i['L96_hi_q'][0])*int(i['L96_lo_q'][1])-int(i['L96_lo_q'][0])*int(i['L96_hi_q'][1]))/(int(i['L96_hi_q'][1])*int(i['L96_lo_q'][1])))
fo=json.load(open('../P1X/out/fore.json')); Gs=[x[1] for x in fo]; Gv=[x[4] for x in fo]; tot=0
for p in sorted(glob.glob('out/pilot/s_*.json')):
    j=json.load(open(p)); s=int(j['s0'][0])*2.**j['s0'][1]; h=int(j['h'][0])*2.**j['h'][1]; A=6*3e-21*np.exp(-1.06*(Gv[-1]-np.interp(s+h,Gs,Gv))); Lam=12*j['T'][0]; d=Lam**2*A*2*j['w']/np.pi*h; tot+=d
print('L96',L,'width',wd,'half-width/L',wd/2/L,'sum dm h',tot,'use of room',tot*L/(wd/2))
