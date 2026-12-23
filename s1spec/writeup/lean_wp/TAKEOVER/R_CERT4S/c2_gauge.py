"""[float] (a) slab.N_arb == nonlinear part of the Lean P1RHS; (b) the gauge equations generate normal velocity -k_ss on the curve."""
import sys; sys.path.insert(0,'/home/claude/s1spec/step4/t3'); sys.dont_write_bytecode=True
import numpy as np
rng=np.random.default_rng(1); M=8; N=512; al=2*np.pi*np.arange(N)/N
k=np.fft.fftfreq(N,1/N)
D=lambda f,m=1: np.fft.ifft((1j*k)**m*np.fft.fft(f)).real
def I0(f):  # int_0^al (f - mean f)
    F=np.fft.fft(f-f.mean()); G=np.zeros_like(F); nz=k!=0; G[nz]=F[nz]/(1j*k[nz]); g=np.fft.ifft(G).real; return g-g[0]
u=rng.normal(size=M)*0.3/np.arange(1,M+1)**1.5
th=sum(u[n-1]*np.sin(n*al) for n in range(1,M+1))
RHS=lambda th: -D(th,4)-(1+D(th))**2*D(th,2)+(1+D(th))*I0(D(th,2)**2)
r=RHS(th); lin=-D(th,4)-D(th,2)
c=-2*np.fft.fft(r-lin).imag/N
from slab import N_arb
from flint import arb
Na=[float(x.mid()) for x in N_arb([arb(float(x)) for x in u])]
print('(a) N_arb (sine coeffs, factor?)',max(abs(np.array(Na)-c[1:3*M+1])),max(abs(c)),'ratio',Na[0]/c[1])
# (b) curve: L, th; X_alpha=(L/2pi) e^{i phi}; time derivative wrt sigma; expected normal vel (N=iT) = -k_ss * dt/dsigma
L=5.3; rr=L/(2*np.pi); phi=-np.pi/2+al+th; Ld=-L*np.mean(D(th,2)**2)
# X_sigma alpha-derivative:
Xda=(Ld/(2*np.pi)+1j*rr*r)*np.exp(1j*phi)
defect=np.mean(np.exp(1j*phi)); print('curve closure defect (not needed: local identity)',abs(defect))
kss=D(th,3)*(1/rr)**3; Vn=-kss*rr**4   # -k_ss*(L/2pi)^4
# X_sigma = Vn iT + Vt T with X_sigma,alpha = Xda :  (Vt' - Vn phi') = Ld/2pi ; (Vn' + Vt phi') = rr*r ; Vt(0)=0
ph=1+D(th); Vt=I0(Vn*ph) ; print('(b) length eq',abs(Ld/(2*np.pi)+np.mean(Vn*ph)))
print('    angle eq',max(abs(D(Vn)+Vt*ph-rr*r)),'scale',max(abs(rr*r)))
