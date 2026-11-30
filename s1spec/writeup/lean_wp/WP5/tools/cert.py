from explore import *
def cert(f,c,ustar):
    p=sp.Poly(c-f,u); d=sp.Poly((u-ustar)**2,u)
    Q,R=sp.div(p,d)
    return Q,R
if __name__=='__main__':
    for name,(X,M,K2,K3,w),cs,us in [('cone',(F(3),F(3,25),F(9,50),F(9,50),F(271,1000)),F(35735,20),sp.Rational(27745,10000)),('far',(F(2),F(3,20),F(3,10),F(3,10),F(17,125)),F(134945,2),sp.Rational(43941,10000))]:
        a=atoms(X,M,K2,K3,w); f=fbar(a,K2)
        Q,R=cert(f,sp.Rational(cs.numerator,cs.denominator),us)
        print(name,[float(x) for x in Q.all_coeffs()[::-1]],[float(x) for x in R.all_coeffs()[::-1]])
