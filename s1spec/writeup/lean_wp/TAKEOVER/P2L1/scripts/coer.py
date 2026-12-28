import sympy as sp
r,ph,ph1,k0,k1,k2,k3,c,x,Q,v,v1,v2,V,G,th,r0,i=sp.symbols('r ph ph1 k0 k1 k2 k3 c x Q v v1 v2 V G th r0 i')
M=sp.Matrix(4,4,lambda a,b: sp.Symbol('M%d%d'%(min(a,b),max(a,b)))); dM=sp.Matrix(4,4,lambda a,b: sp.Symbol('D%d%d'%(min(a,b),max(a,b))))
W,W1,W2=r**2,ph*r**2,(ph1+ph**2)*r**2
F=-W*v2**2-2*W1*v1*v2-W2*v*v2+W*k0**2*v1**2+(W1*k0**2+2*W*k0*k1)*v*v1+(W1*(c*x-Q)+W*(c-k1**2))/2*v**2-2*W*k0*k2*v**2+2*W*k0*v*V
s=sp.Matrix([r*v,r*v1,r*V,G]); ds=sp.Matrix([ph/2*r*v+r*v1,ph/2*r*v1+r*v2,ph/2*r*V+k3*r*v,r**2*(x*k0)*v])
A=sp.Matrix([[ph/2,1,0,0],[0,ph/2,0,0],[k3,0,ph/2,0],[r*(x*k0),0,0,0]])
al=-(c-k1**2)/2-ph*(c*x-Q)/2+2*k0*k2-r0
Q0=sp.Matrix([[al,0,-k0,0],[0]*4,[-k0,0,0,0],[0]*4])
sg=sp.Matrix([M[1,0]+(ph**2+ph1+k0**2)/2,M[1,1]+ph,M[1,2],M[1,3]])
N=dM+A.T*M+M*A+Q0-i*sg*sg.T
dg=(2*(ds.T*M*s)[0]+(s.T*dM*s)[0])+(W1*k0**2+2*W*k0*k1)*v*v1+W*k0**2*(v1**2+v*v2)
lhs=dg-(F+th*W*v2**2+r0*W*v**2)
rhs=(1-th)*(r*v2)**2+2*r*v2*(sg.T*s)[0]+i*(sg.T*s)[0]**2+(s.T*N*s)[0]
print(sp.expand(lhs-rhs))
