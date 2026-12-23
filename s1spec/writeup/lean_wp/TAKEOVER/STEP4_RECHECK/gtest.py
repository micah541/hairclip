import sys,time;sys.path.insert(0,'.');exec(open('garding.py').read().split("if __name__")[0]); ws=json.load(open(S4+'t7/se_widths.json'))['per_slab']
for sl,nss in ((72,(4,16)),(180,(2,8,32))):
    for ns in nss:
        t=time.time();R=slab(sl,ns,ws[str(sl)]);c=cmp(sl,R);print(sl,ns,R.get('G22'),{k:float('%.2e'%v) for k,v in c.items() if v>-1e-3},round(time.time()-t,1),flush=True)
