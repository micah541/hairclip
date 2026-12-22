"""Time origin, flow sign/speed, orientation: Lean Gamma0 data vs P1 slab 0; P1 checkpoints vs velocity -k_ss nu; P1(t96) vs rescaled base slab 2."""
from lib import *
import json
D='/home/claude/s1spec/step4/t3/p1/ckpt/slab_%05d.json'
def fl(v): return float(Fraction(int(v[0]))*Fraction(2)**int(v[1]))
class P1:
    def __init__(s,i):
        d=json.load(open(D%i)); s.t,s.L,s.X0=fl(d['t']),fl(d['L']),fl(d['X0']); s.u=np.array([fl(v) for v in d['xbar']])
    def th(s,a,d=0):
        n=np.arange(1,len(s.u)+1); m=np.outer(np.atleast_1d(a),n); f=[np.sin(m),np.cos(m),-np.sin(m),-np.cos(m)][d%4]
        return f@(s.u*n**float(d))+((-np.pi/2+np.atleast_1d(a)) if d==0 else (1. if d==1 else 0.))
    def k(s,a,j=0): return (2*np.pi/s.L)**(j+1)*s.th(a,j+1)
    def pos(s,a):
        N=2**14; g=2*np.pi*np.arange(N)/N; c=np.fft.fft(np.exp(1j*s.th(g)))/N; f=np.fft.fftfreq(N,1/N); a=np.atleast_1d(a); w=np.abs(c)>1e-17; f,c=f[w],c[w]
        z=np.zeros(len(a),complex)
        for fi,ci in zip(f,c): z+=ci*(a if fi==0 else (np.exp(1j*fi*a)-1)/(1j*fi))
        return s.X0+s.L/2/np.pi*z
# (a) Lean Gamma0 modes
t=open(REPO+'/C1/Gamma0Data.lean').read(); mo=[tuple(map(int,v)) for v in re.findall(r'\(\s*(\d+)\s*,\s*\(?(-?\d+)\)?\s*,\s*\(?(-?\d+)\)?\s*\)',t)]
P=P1(0); L=np.zeros(5000); 
for n,m,e in mo: L[n]=float(Fraction(m)*Fraction(2)**e)
L[2]+=-1.002456557732679018180
print('(a) Lean modes',len(mo),'max |b_lean-b_P1(0)|',np.max(abs(L[1:len(P.u)+1]-P.u)),'tail',np.max(abs(L[len(P.u)+1:])),'dL',P.L-1823474361025053/17592186044416,'dX0',P.X0+1970053018870735/2251799813685248,'t(P1 slab0)',P.t)
a=np.array([0,.3,1.,2.,3.,np.pi]); z=P.pos(a); zz=P.pos(2*np.pi-a); print('    conj symmetry',np.max(abs(zz-z.conj())),'Re X(0),X(pi)',z[0],z[-1],'theta(0),theta(pi)+pi/2',P.th(0.)+np.pi/2,(P.th(np.pi)+np.pi/2)/np.pi,'pi')
# (b) flow sign and speed: normal displacement between checkpoints vs mean of -k_ss
for i,j in ((0,1),(40,41),(80,81),(95,96)):
    A,B=P1(i),P1(j); dt=B.t-A.t; a=np.array([0,.5,1.5,2.5,3.0,3.1,np.pi]); 
    nu=1j*np.exp(1j*(A.th(a)+B.th(a))/2); dn=((B.pos(a)-A.pos(a))*nu.conj()).real/dt; v=-(A.k(a,2)+B.k(a,2))/2
    print(f'(b) {i}->{j} dt {dt:.3e} ratio  normal speed / (-k_ss):',np.round(dn/v,4),' v',np.round(v,3))
    g=2*np.pi*np.arange(16384)/16384; print('    dL/dt',(B.L-A.L)/dt,' -int k_s^2',-(np.mean(A.k(g,1)**2)*A.L+np.mean(B.k(g,1)**2)*B.L)/2)
# (c) P1 slab 96 near alpha=pi against the rescaled base at slab 2
A=P1(96); print('(c) t96',A.t,'tip Re',A.pos(np.pi),'k_tip(increasing alpha)',A.k(np.pi),'k(far)',A.k(0.),'theta(pi)',A.th(np.pi)/np.pi,'pi')
for tc in('-1','+1'):
    B=Base(f'{OUT}/base_2_{tc}.npz'); sc=np.exp(B.lnlam); l=np.array([0.,1,3,8,20,60,200,B.ell])
    al=np.pi-l*sc*2*np.pi/A.L; tip=A.pos(np.pi)[0].real; zP=(A.pos(al)-tip)/sc-2.500806276619802; print('   base2 tc',tc,'t',B.t,'ell*lam*2/L',B.ell*sc*2/A.L,'|z diff|',np.abs(zP-B.pos(l)),'\n      wrong side (alpha=pi+l):',np.abs((A.pos(2*np.pi-al)-tip)/sc-2.500806276619802-B.pos(l))[:6])
