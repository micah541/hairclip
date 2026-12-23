import sys;sys.path.insert(0,'.');A=sys.argv[1:];src=open('coer.py').read().split("if __name__=='__main__'")[0];exec(src)
fixed();SL=Slab(int(A[0]))
for a in A[1:]:
    tc,hw,c=map(float,a.split(','));ok,d=run(SL,tc,hw,c,verbose=len(sys.argv)>99);print(a,ok,{k:(v if not isinstance(v,(list,float)) else ([float('%.3g'%x) for x in v] if isinstance(v,list) else float('%.4g'%v))) for k,v in d.items()},flush=True)
