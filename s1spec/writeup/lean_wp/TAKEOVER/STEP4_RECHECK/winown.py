"""FLOAT recheck (160-bit point values, Chebyshev differentiation in ln y; no enclosure) of the windows E_j=int (28/y)(D^j v)^2 ds, v=f-1.3056 alpha y^1.0246, sliding [y0,1.5y0], and of the shells [14,60] in f-U_1, slab 180."""
import sys; sys.path.insert(0,'.'); from outer import *; from flint import acb; import time
_n='/home/claude/s1spec/step3nl/'; sys.path[:0]=[_n+'agent_int/v3',_n+'agent_mod',_n,'/home/claude/s1spec/step3']; import c4fun as C4; ctx.prec=160
GL=[arb.legendre_p_root(24,k,weight=True) for k in range(24)]
class Base:
    def __init__(s,W,t,xmax=75.):
        B=W.at(arb(t)); s.B=B; s.E=[]; th=-arb.pi()/2; G=acb(-DS1)
        for E in B.els:
            if float(E.x.mid())>xmax: break
            c=[z.mid() for z in E.ser(0.,0.,0,12)]; P=arb_poly(c); h=E.h.mid(); T=(P.integral()*h+th); s.E.append((E.x.mid(),h,P,T,G)); G=s.G(len(s.E)-1,arb(1)); th=T(arb(1)).mid()
        s.xs=[float(e[0]) for e in s.E]
    def G(s,i,u):
        x,h,P,T,G=s.E[i]; m=max(1,int(np.ceil(float(h)*float(u)/.5))); r=acb(0)
        for j in range(m):
            for z,w in GL: a=T((j+(1+z)/2)*u/m); r+=acb(a.cos(),a.sin())*w
        r=G+r*u*h/(2*m); return acb(r.real.mid(),r.imag.mid())
    def at(s,x):
        i=max(0,int(np.searchsorted(s.xs,float(x.mid()),side='right'))-1); X,h,P,T,G=s.E[i]; u=((x-X)/h).mid(); return s.G(i,u),T(u).mid(),P(u).mid(),(P.derivative()(u)/h).mid()


TH=arb('1.8617364190163337'); n=22; c=np.cos(np.pi*np.arange(n+1)/n)[::-1]; w=np.array([.5]+[1]*(n-1)+[.5])*(-1.)**np.arange(n+1); Dm=np.array([[0 if i==j else w[j]/w[i]/(c[i]-c[j]) for j in range(n+1)] for i in range(n+1)]); Dm-=np.diag(Dm.sum(1))
gz,gw=np.polynomial.legendre.leggauss(40); IP=np.array([[1/(z-cj)*wj for cj,wj in zip(c,w)] for z in gz]); IP/=IP.sum(1)[:,None]
def E(fv,a,b,J):
    s=np.log(a)+(c+1)/2*np.log(b/a); y=np.exp(s); v=np.array([fv(q) for q in y]); o=[]
    for j in range(J): g=IP@v; Y=np.exp(np.log(a)+(gz+1)/2*np.log(b/a)); o.append(np.sum(gw*28/Y*g*g)*np.log(b/a)/2); v=Dm@v*2/np.log(b/a)
    return np.array(o)
W=Whole(180); pin=json.load(open(S4+'p2/out/h1slab/win_summary.json')); mw=np.zeros(4); ms=np.zeros(3)
for t in [float(v) for v in sys.argv[1:]]:
    t0=time.time(); B=Base(W,t,400.); h=json.load(open(S4+'p2/out/t9_h1_p%s_coh_s180.json'%t)); al,xc,lam=[(arb(h[k][0])+arb(h[k][1]))/2 for k in('alpha','xc','lam')]; rot=acb(TH.cos(),-TH.sin())
    def at(y,shell):
        x=arb(y+2.2491)
        for _ in range(5): G,th,_,_=B.at(x); Y=((G-xc)/lam*rot).real; x=(x-(Y-arb(y))*lam/(th-TH).cos()).mid()
        G,th,_,_=B.at(x); f=(th-TH).tan()
        if shell: xs=arb(y)+arb('2.249077651121112'); ps=C4.PSI.jets_any(xs,float(xs.mid()),3)[1]; hh=C4.H2.jets_any(xs,float(xs.mid()),3)[1]; return float((f-al*ps-al*al*hh).mid())
        return float((f-arb('1.3056')*al*(arb(y).log()*arb('1.0246')).exp()).mid())
    wd=[(y0,E(lambda y:at(y,0),y0,1.5*y0,4)) for y0 in (50,80,120,170,210,240,253)]; m=np.max([v for _,v in wd],0); mw=np.maximum(mw,m)
    ed=[14.,15,16.5,18,20,22,24,26,28,30,32,35,40,46,53,60]; sh=sum(E(lambda y:at(y,1),a,b,3) for a,b in zip(ed,ed[1:])); ms=np.maximum(ms,sh)
    print('t',t,'windows max',m,'argmax y0',[wd[int(np.argmax([v[j] for _,v in wd]))][0] for j in range(4)],'shells',sh,round(time.time()-t0),'s',flush=True)
print('own/pinned windows',mw/np.array(pin['windows_max']),'shells',ms/np.array(pin['shells']))
