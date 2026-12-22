"""Root cause test: turning defect at tc=.3 on this machine for (a) proof-tree store, (b) the kit store re-polished on this machine; one-ulp sensitivity to each tip knot;
and a search for the 1-ulp knot changes that make the proof-tree store closed (greedy on the slab-40 defect and checked on slabs 3, 100, 180)."""
import sys; sys.dont_write_bytecode=True
exec(open('r6_resid.py').read().split("for sl in map")[0]); m7=open('r7_mesh.py').read(); exec("def turn"+m7.split("def turn")[1].split("from fractions")[0])
A0=S+'t1/polished_v2'; K='/home/claude/s1spec/kit4bv4_run_wsl1/step4/t1/polished_v2'
def setx(B,v): B.mesh.xtip=v; B._mesh_tms(); B._scalars()
import json
for sl in (3,40,100,180): print(sl,'proof tree %.3e'%turn(SlabBase(sl,poldir=A0)),'kit store %.3e'%turn(SlabBase(sl,poldir=K)),flush=True)
B=SlabBase(40,poldir=A0); v0=B.mesh.xtip.copy(); t0=turn(B); g=[]
for j in range(1,40):
    r=[]
    for s in (1,-1): v=v0.copy(); v[j]=np.nextafter(v[j],s*np.inf); setx(B,v); r.append(turn(B)-t0)
    g.append(r)
print('one-ulp changes of the defect: ',[ '%d:%.1e/%.1e'%(j+1,*r) for j,r in enumerate(g)])
json.dump(dict(t0=t0,g=g),open('r7c.json','w'))
