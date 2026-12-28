"""ray chain gP against the position integral (acb.integral of the Lean base), three points per cell on 60 cells; tip chain likewise; breaks of psi3,h2 and of f3 against the cell ends"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN5/scripts/')
from chain import *
B=Base(180,arb(1)); ctx.prec=256; iu=acb(0,1); G=[acb(0)]
def le(nm,a,b,c=None,strict=False):
    if not ((a<b) if strict else (a<=b)): print('BAD',nm,c)
def gi(e,a,b): pl=acb_poly(B.I[e]); h=B.h[e]; xe=B.x[e]; c0=B.th0[e]-arb.pi()/2; return acb.integral(lambda z,_:(iu*(c0+h*pl((z-xe)/h))).exp(),acb(a),acb(b),abs_tol=arb('1e-50'),rel_tol=arb('1e-50'))
def gp(x):
    e=B.el(x)
    while len(G)<=e: k=len(G)-1; G.append(G[k]+gi(k,B.x[k],B.x[k+1]))
    return G[e]+gi(e,B.x[e],x)
for f in ('c6tipG','c6rayG'):
    F=json.load(open(T+'WITN3/out/%s_table.json'%f)); u=set(); C=Chain(F,B,2 if 'tip' in f else 3,le,u); w=arb(0); n=0; nel=max(z['nel'] for z in C.c)
    for k in range(0,C.N+1,max(1,C.N//60)):
        z=C.c[k]
        for q in (z['x'],(z['x']+z['x1'])/2,z['x1']):
            d=C.g(k,A_(q))-gp(A_(q)); r=(up(d.real)+up(d.imag))/A_(z['eg']); w=w.max(r.upper()); n+=1; assert r<1
    print(f,'points',n,'max |gP-g|/eg',w.str(5),'max elements met by a J',nel,'xend',float(C.xe),'l',float(B.l),'max eg',max(float(z['eg']) for z in C.c))
import importlib.util
sys.path.append(T+'S1FINE/scripts'); sp=importlib.util.spec_from_file_location('s1base',T+'S1FINE/scripts/base.py'); sb=importlib.util.module_from_spec(sp); sp.loader.exec_module(sb)
F=json.load(open(T+'WITN3/out/c6tipG_table.json')); t=sorted(P(F['t.%d'%i]) for i in range(1006) if F['t.%d'%i]!='xChi1')
for b in sb.BR: d=min(abs(b-x) for x in t); print('break',float(b),'dist to nearest cell end',float(d))
