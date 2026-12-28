"""All frame integrals of the stored table at the PRINTED cell ends (own Gauss, 16 nodes): |I - I0| / r0; count of violations; sums with own values."""
p='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_WITN3/scripts/tip.py'
src=open(p).read().split('hp=arb.pi()/2;')[0]
exec(compile(src,p,'exec'),globals())
G=[arb.legendre_p_root(16,k,weight=True) for k in range(16)]; viol=[]; tot=[[arb(0)]*4 for _ in range(3)]; ds=[[arb(0)]*4 for _ in range(3)]; short=[]
for c in range(tip['kE']):
    z=tb[c]; a,b=FR(z['s'][0]),FR(z['s'][1]); m=FR(z['m']); h=(b-a)/2; pc_=[arb_poly([arb(int(v))/arb(2)**120 for v in q]) for q in z['c']]
    if len(z['s'][1])<28 and '.' in z['s'][1]: short.append((c,z['s'][1]))
    N_=[(a+h*(1+r),wt*h) for r,wt in G]; V=[(wt,[FA(i,x) for i in range(3)],[pc_[0](x-m),pc_[1](x-m),-(sb.psi3(x)+2*q0[2]*sb.h2(x)),pc_[2](x-m)]) for x,wt in N_]
    for i in range(3):
        for k in range(4):
            I=sum((wt*F[i]*C[k] for wt,F,C in V),arb(0)); I0,r0=z['I'][i][0][k]; d=I-arb(int(I0))/arb(2)**130; tot[i][k]+=I; ds[i][k]+=abs(d); q=float(abs(d).lower()/FR(r0))
            if q>1: viol.append((c,i,k,round(q,3)))
o=dict(cells_with_short_printed_end=len(short),examples=short[:4],violations=len(viol),cells=sorted({v[0] for v in viol}),max=max(viol,key=lambda v:v[3]),gram=[[float(tot[i][k]-(i==k)) for k in range(3)] for i in range(3)],start=[float(tot[i][3]) for i in range(3)],half_R=float(R/2),sum_abs_diff=[[float(x) for x in r] for r in ds])
print(json.dumps(o,indent=0)); json.dump(o,open(T+'R_WITN3/out/tipint.json','w'),indent=0)
