import sys;sys.path.insert(0,'.');exec(open('garding.py').read().split('if __name__')[0])
W=Whole(2)
for t in (arb(-.5),arb(-.5,.05),arb(-.5,.5)):
    B=W.at(t); print('t',t,B.c,B.b)
    for e in (3,20,39,45,60,80,100,119):
        E=B.els[e];C=Cell(E,B,0.,.1); J=jets(C,C.S[1]); C2=C; m=C.rng(lambda S:mu(wj(C,S,WW)[0],jets(C,S)['b2'],jets(C,S)['c1v'],jets(C,S)['c1vp'],jets(C,S)['c0v']))
        print(e,E.x,E.h,[C.d(C.S[1],C.S[1]['k'],i).coeffs()[0] for i in range(5)],E.Qat(.05),m)
