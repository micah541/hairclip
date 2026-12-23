import sys;sys.path.insert(0,'.');exec(open('garding.py').read().split("if __name__")[0]); ws=json.load(open(S4+'t7/se_widths.json'))['per_slab']
for a in sys.argv[1:]:
    sl,ns=map(int,a.split(',')); t=time.time(); R=slab(sl,ns,ws[str(sl)]); print(a,round(time.time()-t,1),{k:(float('%.6g'%v) if isinstance(v,float) else v) for k,v in R.items()}); print('  mine/pinned-1:',{k:float('%.2g'%v) for k,v in cmp(sl,R).items()},flush=True)
