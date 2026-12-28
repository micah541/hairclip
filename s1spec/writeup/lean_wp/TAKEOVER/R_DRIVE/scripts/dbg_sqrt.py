from flint import arb,ctx
ctx.prec=151
r=arb(0,1e-46)
print('abs',abs(r),'sq of abs',abs(r)**2,'sqrt',(abs(r)**2).sqrt(),'x*x',r*x if False else r*r, (r*r).sqrt())
x=arb(1e-46,1e-46); print((x*x).sqrt(),(x**2).sqrt())
