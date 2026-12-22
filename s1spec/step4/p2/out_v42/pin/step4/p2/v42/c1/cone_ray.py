"""C1_AUDIT check: the Lean cone centres are ray coordinates y in [300,380] of the hand-off frame (Defs2Families.lean:158); stage t9_lemmaO_v33_arb certifies
hand-off RADIUS in [300,380].  Here: for every row, every s-ball cell that can contain a true-curve point with ray coordinate in [rlo, rlo+10]
is among the centre cells used by the certified H1 row (cells meeting base arclength [rlo+2, rlo+12.6]).  Same positions as the pinned script.  Read only."""
import sys, os, json, math, resource
sys.path.insert(0,'/home/claude/s1spec/step4/t6'); sys.path.insert(0,'/home/claude/s1spec/step4/p2/t9h'); sys.path.insert(0,'/home/claude/s1spec/step4/p2')
from flint import arb, acb, arb_poly, ctx
import basegeo
ctx.prec=96
S4='/home/claude/s1spec/step4/p2'
OUT=sys.argv[1]; NS=48; SLAB=180; X0=2.2490776515
U=lambda v: math.nextafter(float(v.upper()),math.inf); Lo=lambda v: math.nextafter(float(v.lower()),-math.inf)
amp=json.load(open(f'{S4}/t8se/constants/amp_A1_w180.json')); sF0=arb(repr(amp['handoff']['at_Ybar']['sqrtF'][0])); YB=arb('1e-12')
FR=json.load(open(f'{S4}/out/t9_cone_kch.json'))['frame']; SH=arb(repr(FR['shift']))
lam=arb(FR['lam'][0]).union(arb(FR['lam'][1]))+SH*arb(0,1); xc=arb(FR['xc'][0]).union(arb(FR['xc'][1]))+SH*arb(0,1)
TH=arb('1.8617364190148','5.2e-11'); rotc=TH.cos(); rots=TH.sin()          # step4_proof_v3 s:T9: Theta = 1.8617364190148 +- 5.2e-11 [cert there]
def at_dt(g,i,s):
    el=g.els[i]; T_=g.T; sh=arb_poly([arb(T_.mid()),arb(1)]); dl=arb(0,T_.rad())
    tv=lambda tp: tp(sh)(dl); tvd=lambda tp: tp.derivative()(sh)(dl)
    Gr,Gi=el['G'].at(s); Pr,Pi=el['Pg'].at(s)
    return acb(tvd(Pr),tvd(Pi))*acb(tv(Gr),tv(Gi))+acb(tv(Pr),tv(Pi))*acb(tvd(Gr),tvd(Gi))
g0=basegeo.Geo(SLAB,4.0e5,arb(0)); gB=basegeo.Geo(SLAB,4.0e5,arb(0,1)); C=[]
for i in range(len(g0.els)):
    for j in range(NS):
        sb=arb(-1+(2*j+1)/NS,1/NS); xb=gB.at(i,sb)['x']
        lo,hi=Lo(xb),U(xb)
        if hi<200 or lo>520: continue
        G=g0.at(i,sb)['Gam']+arb(0,1)*at_dt(gB,i,sb)
        e=U(arb('1.6352e4')*YB+sF0*(arb(max(hi-X0,28.0))**3/84).sqrt())
        y=((G.real-xc)*rotc+G.imag*rots)/lam; y=y+arb(0,e*1.001)
        C.append((i,j,lo,hi,Lo(y),U(y)))
rows=[]
for rlo in range(300,380,10):
    cen={(c[0],c[1]) for c in C if c[3]>=rlo+2.0 and c[2]<=rlo+12.6}
    sel=[c for c in C if c[5]>=rlo and c[4]<=rlo+10]
    miss=[c for c in sel if (c[0],c[1]) not in cen]
    rows.append(dict(row=[rlo,rlo+10],ray_cells=len(sel),centre_cells=len(cen),missing=len(miss),missing_cells=miss))
# room at the top: arclength at slab time t=0 of ray coordinate 380 (point value)
best=None
for i in range(len(g0.els)):
    for j in range(200):
        s=arb(-1+j/100); q=g0.at(i,s); x=float(q['x'].mid())
        if 380<x<385:
            y=float((((q['Gam'].real-xc)*rotc+q['Gam'].imag*rots)/lam).mid())
            if best is None or abs(y-380)<abs(best[1]-380): best=(x,y,float(abs(q['Gam']).mid()))
d=dict(ok=all(r['missing']==0 for r in rows),rows=rows,point_t0_x_y_radius=best,ybelow14_note='cells with base arclength in [200,520] only; ray coordinate is increasing (h4_true.json)',maxrss_MB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
json.dump(d,open(OUT,'w'),indent=1); print(json.dumps({k:v for k,v in d.items() if k!='rows'})); print([(r['row'],r['ray_cells'],r['centre_cells'],r['missing']) for r in rows])
