"""Lemma 4b constants recomputed (arb) from the lemma's formulas; interpolation constants derived here: c1=sup(rho''/rho)/2, K_line=eps^(-1/4)/(2 sqrt2) (Fourier: int dk/2pi/(1+eps k^4))."""
from flint import arb,ctx; import json; ctx.prec=100
e=arb('1e-5'); ei=3*e; mu=arb('.036'); XE=arb('34.249077651121112'); rho=lambda x:(-((1+x*x).log()*2/3).exp()/4).exp(); P1=XE/(3*((1+XE*XE).log()/3).exp()); c1=arb('.5804')
s=(1/(2*e.sqrt())+c1).sqrt(); m=3*arb(3).sqrt()/16; CA=(m*(e**-1)*(1/e.sqrt())+c1/(4*e)).sqrt()+P1/2*(1/(2*e.sqrt())+c1); Kl=1/(ei.sqrt().sqrt()*2*arb(2).sqrt())
H2=lambda x:sum(q*(x**p-arb('16.25')**p)/p for q,p in ((1,1),(2,3),(1,5)))
Ke=((P1+2*s)/rho(arb('16.25'))).sqrt(); ce=(Ke**2+H2(XE)/mu).sqrt(); ce31=((P1+2*s)/rho(arb('31.249'))).sqrt(); com=arb('1.461804'); c3=(1+XE*XE)*(Kl*com/mu).sqrt(); T=json.load(open('/home/claude/s1spec/step4/p2/v43/out/nl_terms43.json'))['tip_box']
print('Ke(16.25)',Ke.str(8),T['K_e_16'],'C_A',CA.str(8),T['C_A'],'K_line',Kl.str(8),T['K_line'],'c_e(X_E)',ce.str(8),T['c_e'],'c_e1(X_E)',c3.str(8),T['c_e1'],'c_e1 on x<=16.25',(2*CA/rho(arb('16.25'))).sqrt().str(8))
