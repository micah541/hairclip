import sys;sys.path.insert(0,'.');exec(open('farg.py').read().split("\nif __name__")[0])
s=lambda v:sum(v)**.5
for sl in map(int,sys.argv[1:]):
    W_=Whole(sl); P=json.load(open(S4+'t7/constants.json'))['slabs'][str(sl)]['farg']; print(sl,P['sqrt_lmax_G0'],P['sqrt_lmax_G2'],P['sqrt_lmax_G2E'],P['norm_chi_g_min'][2])
    for t0 in (1,):
        for hw in (0,1/64,1/8):
            r=one(sl,arb(t0,hw),W_); print(t0,hw,s(r['G0']),s(r['G2']),s(r['GE']),r['n'][2],flush=True)
