import sys;sys.path.insert(0,'.');exec(open('garding.py').read().split("if __name__")[0])
sl=int(sys.argv[1]); W=Whole(sl)
def f22(C,S): w_,_=wj(C,S,RHO); J=jets(C,S); return -mu(w_,J['b2'],2*J['b2p']+J['b1'],2*J['b2pp']+J['b1p'],J['b2pp']+2*J['b1p']+J['b0'])
def scan(tc,hw,w,top,hx0):
    B=W.at(arb(tc,hw)); L=[]
    for e,ua,ub in cellsof(B,0.,top,hx0):
        C=Cell(B.els[e],B,ua,ub); L.append((up(C.rng(lambda S:f22(C,S))),e,ua,ub))
    return sorted(L)[-4:]
for hx in (.02,.005,.00125): print('tc=0 point, hx',hx,scan(0.,0,None,1.,lambda x:hx),flush=True)
print('full',scan(0.,0,None,34.25,lambda x:.02 if x<2 else .1))
