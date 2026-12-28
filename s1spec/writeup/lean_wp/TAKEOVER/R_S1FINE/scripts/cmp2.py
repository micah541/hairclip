import sys,pickle; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
from flint import *
A=lambda t:arb(*t); ctx.prec=500
d=pickle.load(open(T+'S1FINE/data/prof_A.pkl','rb')); o=pickle.load(open(T+'S1LINK/data/prof_sf1.pkl','rb'))
ev=lambda c,t:arb_poly([A(z) for z in c])(t); h=arb(1)/16; c=[0,0]; first=None; wn=0; no=0
for i in range(1280):
    for t in (arb(0),h/3,h):
        for j in range(4):
            O=ev(o['pieces'][i][j],t); P=ev(d['pieces'][i][j],t); no+=not P.overlaps(O)
            if not P.contains(O):
                if O.rad()<P.rad(): c[0]+=1; first=first or (i/16,j,P,O)
                else: c[1]+=1; wn=min(wn or 99,i/16)
print('no overlap',no,'not contained although Newton ball smaller',c[0],first,'; Newton ball wider (x from)',c[1],wn)
