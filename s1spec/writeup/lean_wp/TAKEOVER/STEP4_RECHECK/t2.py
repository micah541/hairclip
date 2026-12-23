import sys;sys.path.insert(0,'.');exec(open('c3.py').read().split("\nif __name__")[0])
for sl in map(int,sys.argv[1:]):
    SL=Slab(sl); P=json.load(open(S4+'t7/constants.json'))['slabs'][str(sl)]['C3']; print(sl,P['mbar'],P['Cx_full'],P['nV_min'])
    for t,h in ((-1.,1e-7),(1.,1e-7),(.984375,1/64),(.96875,1/32),(.9375,1/16)): r=ball(SL,t,h); print(t,h,r['mbar'],r['Cx_full'],r['nV'],flush=True)
