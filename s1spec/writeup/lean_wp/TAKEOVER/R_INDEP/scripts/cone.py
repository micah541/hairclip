"""Delta check M-4: the cone lemma of s1link.py. (a) sympy: y-system, C, u0; (b) the two inequalities on random states; (c) tail numbers of s1_proof.tex Prop. 2; (d) third route: decaying
solution found by plain float shooting inside the step-1 box, distance to prof.pkl."""
import sympy as sp,random,math,pickle
k,m,p,q,a=sp.symbols('k m p q a',positive=True); d=(1+k*p)/(3*q); C=sp.Matrix([[0,1,0],[0,0,1],[-1,0,0]]); u0=sp.Matrix([1,-1,1])/sp.sqrt(3)
y=sp.Matrix([k,m/a,p/(4*a*a)]); f={k:m,m:p/4,p:-k*q,a:a*d}; dy=y.applyfunc(lambda e:sum(sp.diff(e,z)*v for z,v in f.items()))
r=(dy-(a*C*y+d*sp.diag(0,-1,-2)*y)).applyfunc(lambda e:sp.simplify(e.subs(q,4*a**3))); print('y-system residual',list(r),' a^3=q/4: a\'/a =',sp.simplify(sp.diff((q/4)**sp.Rational(1,3),q)*(1+k*p)/(q/4)**sp.Rational(1,3)-d))
print('C u0=-u0',list(C*u0+u0),'C^T C=1',C.T*C==sp.eye(3),'sym part on u0-perp',(((C+C.T)/2)-(sp.eye(3)/2-sp.Rational(3,2)*u0*u0.T)).applyfunc(sp.simplify)==sp.zeros(3))
random.seed(1); bad=0; s3=math.sqrt(3)
for _ in range(200000):
    e=random.choice((.1,.05,.03)); A=random.uniform(1.2,3); D=random.uniform(0,.1)
    U=random.uniform(-1,1); w=[random.gauss(0,1) for _ in range(3)]; s=(w[0]-w[1]+w[2])/s3; w=[w[0]-s/s3,w[1]+s/s3,w[2]-s/s3]; n=math.sqrt(sum(z*z for z in w))
    def dq(V):
        v=[z*V/n for z in w]; Y=[v[0]+U/s3,v[1]-U/s3,v[2]+U/s3]; Z=[A*Y[1],A*Y[2]-D*Y[1],-A*Y[0]-2*D*Y[2]]; du=(Z[0]-Z[1]+Z[2])/s3; return 2*sum(v[i]*Z[i] for i in range(3)),2*U*du,Y
    V=e*abs(U); dv,du,Y=dq(V)
    if dv-e*e*du < e*U*U*(3*A*e-4*D*(1+e)*math.sqrt(1+e*e))-1e-12: bad+=1
    ab=lambda z:abs(z)
    if ab(Y[0]+Y[1])>math.sqrt(2)*e*abs(U)+1e-13 or ab(Y[1]+Y[2])>math.sqrt(2)*e*abs(U)+1e-13: bad+=1
    for i in (0,2):
        if abs(U)*(1-math.sqrt(2)*e)>s3*abs(Y[i])+1e-13: bad+=1
    V=e*abs(U)*random.uniform(1,50); dv,du,Y=dq(V)
    if dv<V*V*(A-4*D*math.sqrt(1+1/e**2))-1e-12*(1+V*V): bad+=1
print('random states violating an inequality',bad)
mu=2**(1/3); eps=1.534668e-4; R=eps+6.06e-7+2*2.10e-6; print('tail: |p|<=4 mu^2 R =',4*mu*mu*R,'|k|<=',R,'|kp|<=',4*mu*mu*R*R,'q-sigma>=',-4*mu*R*R)
