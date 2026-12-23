import json,glob
from fractions import Fraction as F
import numpy as np
from flint import arb,acb,ctx
ctx.prec=160
S4='/home/claude/s1spec/step4'
r=json.load(open(S4+'/t3/p1/ckpt/slab_00096.json')); z=np.load(S4+'/t3/p1/ckpt/slab_00096.npz')
e96=[F('4.5754046918e-15'),F('4.6775304378e-13'),F('6.8620782601e-11'),F('1.2812898986e-8'),F('2.9634409772e-6')]
# C1 rigorous radii in arb
G=z['G'];w=z['w'];box=z['box'];M,d=G.shape
col=[sum((abs(arb(float(G[i,k])))*arb(float(w[k])) for k in range(d)),arb(0)) for i in range(M)]
for j in range(5):
    s=sum(((arb(float(box[i]))+(col[i] if i<M else 0))*arb(i+1)**j for i in range(len(box))),arb(0))+arb(float(r['T']))*arb(len(box))**(j-5)/(5-j)
    e=arb(e96[j].numerator)/arb(e96[j].denominator)
    print('[cert] e_%d'%j, s.str(14),'<= lit',e96[j].__float__(), bool(s<=e))
for f in sorted(glob.glob(S4+'/p2/**/switch*.json',recursive=True)):
    try: b=json.load(open(f))['raw']['meta']
    except Exception: continue
    print(f.replace(S4,''), 'lit <= ball',all(e96[j]<=F(b['ball'][j]) for j in range(5)),'dL',b['dL'],'ckpt',b['ckpt'])
Lm=F(int(r['L'][0]))*F(2)**int(r['L'][1]); Lr=F(int(r['L'][2]))*F(2)**int(r['L'][3]); print('[cert] rL/(Lm-rL)',float(Lr/(Lm-Lr)))
g=json.load(open(S4+'/t2/gamma0_final.json')); c=F(int(g['b_j_center_exact']['man']))*F(2)**int(g['b_j_center_exact']['exp']); hw=F(g['b_j_halfwidth'])
lo=F('-1.00245655773267901818047079046973376427630764');hi=F('-1.00245655773267901818045451624389224631924883')
c128=arb(int(g['b_j_center_exact']['man']))*arb(2)**int(g['b_j_center_exact']['exp'])
print('[cert] b2 interval: excess over centre+-hw',float(c-hw-lo),float(hi-c-hw),' slack: eps0*2^-6=1.6e-32, 1e-12*hw=8e-36')
t=json.load(open(S4+'/p2/out/t1clock.json')); print('dt',t['dt_true'],'theta_max',t['theta_max'], F('8.075e-6')>=F(t['dt_true'][1]))
# geometry of the end centre
u=np.array([float(F(int(m))*F(2)**int(e)) for m,e in r['xbar']]); n=np.arange(1,len(u)+1)
N=1<<16; al=np.arange(N)*2*np.pi/N
U=np.zeros(N//2+1);U[1:len(u)+1]=u; k=np.arange(N//2+1)
th=np.fft.irfft(-1j*U*N/2,N); v=np.fft.irfft(k*U*N/2+0j,N); L=float(Lm)
T=np.exp(1j*(-np.pi/2+al+th)); print('[float] closure |mean T|',abs(T.mean()),'tangent at 0,pi',T[0],T[N//2])
K=2*np.pi/L*(1+v); print('[float] kappa(0),kappa(pi)',K[0],K[N//2],'max|1+v|',abs(1+v).max(),'max|k|',abs(K).max(),'argmax alpha',al[abs(K).argmax()])
print('[float] energy',(2*np.pi/L)*np.sum((1+v)**2)*2*np.pi/N)
