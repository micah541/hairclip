"""TimeE.dOs, own route: y in [16,1.9 l] whole range (balls on 4 pieces per element of [y_min,l]), at 5 times per slab (points), all 179 slabs; and whole slab time (64 balls in s) for slabs 2, 80, 180 (elements < 1000 only through |kappa'| on balls).
Condition with C from dO_run1.json: C <= c and sg(7/2 k^2 - 3/4 C + 9/50) <= 4 C.   Since the bracket is negative when k^2 < (3/4 C - 9/50)/3.5 the condition holds with any sg."""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts'); sys.argv=['x']
from lb import *
CR={r['slab']:arb(r['c_min']) for r in json.load(open(T+'WITN3/out/dO_run1.json'))['rows']}; bad=[]; w0=-9e9; kmx=0; cr=9
z1=arb(0,1); up=lambda v:abs(v).upper()
def one(i,s,tag):
    global w0,kmx,cr
    B=Base(i,s,128); C=CR[i]
    if not C<=B.c: bad.append((tag,i,'c',str(s)))
    cr=min(cr,float((B.c/C).lower())); l=B.l
    for e in range(B.n+1):
        xr=B.x[e+1]
        if xr<16: continue
        lo=B.x[e] if B.x[e]>=16 else arb(16); u0=(lo-B.x[e])/B.h[e]
        for q in range(4):
            c=u0+(1-u0)*Q(2*q+1,8); hw=up((1-u0)/8)*Q(1001,1000); pl=B.D[e][1](arb_poly([arb(c.mid()),1])).coeffs(); hw=hw+c.rad(); k=(sum((up(y)*hw**m for m,y in enumerate(pl)),arb(0))/B.h[e]).upper(); br=Q(7,2)*k*k-Q(3,4)*C+Q(9,50); kmx=max(kmx,float(k)); 
            yl,yh=(B.x[e]+B.h[e]*(c-hw)),(B.x[e]+B.h[e]*(c+hw)); v=[br*sg(yh if br>0 else yl.max(arb(16)))-4*C]; Y=2*l-yl
            if not yh<l/10: v.append(br*sg(Y.min(l*Q(19,10)) if br>0 else l)-4*C)
            for t in v:
                w0=max(w0,float(t.upper()))
                if not t<=0: bad.append((tag,i,e,float(t)))
for i in range(2,181):
    a=982986695892350/2**50 if i==2 else 0.
    for s in (a,(3*a+1)/4,(a+1)/2,(a+3)/4,1.): one(i,arb(s),'pt')
print('points',len(bad),bad[:4],w0,kmx,cr,flush=True)
for i in (2,80,180):
    a=982986695892350/2**50 if i==2 else 0.; NB=256
    for k in range(NB): one(i,arb(a+(1-a)*(2*k+1)/(2*NB))+z1*((1-a)/(2*NB)*1.0001),'ball')
    print(i,len(bad),bad[-2:],w0,kmx,cr,flush=True)
json.dump(dict(bad=bad[:20],nbad=len(bad),worst=w0,kmax=kmx,c_over_C=cr),open(T+'R_WITN4/out/dOx.json','w'))
