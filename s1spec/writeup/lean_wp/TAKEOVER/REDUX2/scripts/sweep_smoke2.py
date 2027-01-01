"""Float smoke test, second part (fields with their own evaluators): CellsCert, HJWCertN, SweepList/SweepTail, LaunchLink, NumNl0 (literal QR by differences) at
degenerate and extreme points.  NOT a certificate.  usage: sweep_smoke2.py cells sweep launch nl0"""
import sys,os,math,itertools,random,time
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1FINE/scripts'); random.seed(2)
def cells():
    import cells as C; from cells import E,NS,A,Rec
    H=E[NS+'HJWN.hH']; tot=lambda a,x:(lambda N:E[NS+'Cells.totS_H'](a,N,E[NS+'EIS.supsV'](C.eiC,N),E[NS+'E02S.ssetSup'](C.e02C,C.eiC,N))+E[NS+'Cells.totS_L'](a,N)-E[NS+'Cells.totS_NEG'](N))(E[NS+'Cells.normsOfVState'](x))
    T=E[NS+'Cells.A15.table']; w=(-9,None); bad=0; n=0
    def states(hi,ls):
        for s in ([1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,1,1,1],[5,1,3,1],[1,5,0,2])+tuple([random.random()**3 for _ in range(4)] for _ in range(25)):
            t=sum(s); r=[math.sqrt(z/t*float(hi)*ls) for z in s]
            for D in (0,1e-3,1,30,1e3,1e6):
                for V in (0,1e-3,1,30,1e3,1e6):
                    sc=[1/math.sqrt(float(z)) for z in(C.EPS,C.ME)]; yield Rec(A=A(C.Fr(r[0])),B=A(C.Fr(r[1]*sc[0])),V0=A(C.Fr(r[2]/math.sqrt(float(C.MU)))),V2=A(C.Fr(r[3]*sc[1])),D4=A(C.Fr(D*math.sqrt(float(hi))*sc[0])),V4=A(C.Fr(V*math.sqrt(float(hi))*sc[1])))
    ly=E[NS+'Cells.lyap']
    for nm,c,U,F0 in [('march%d'%i,s.cell,s.cell.U,T.F0) for i,s in enumerate(list(T.steps))]+[('anchor',Rec(aup=T.tail.astar,lo=T.tail.lo,hi=T.tail.hi),T.tail.Us,0)]:
        w=-1e300
        for ls,l0 in ((1-1e-12,0),(float(A(c.lo)/A(c.hi))*(1+1e-12),1)):
            for x in states(A(c.hi),ls):
                for a in (0,c.aup):
                    v=tot(A(a),x)+A(F0)-A(U)*ly(x); n+=1; w=max(w,float(v/ly(x))); bad+=float(v)>0
        print('CellsCert',nm,'max (totS+F0-U lyap)/lyap =',w,flush=True)
    for nm in 'UT':
        c=E[NS+'HJWN.cell%sQ'%nm]; hp=E[NS+'HJW.hPart']; r2=E[NS+'HJWN.rad2']; Q2=E[NS+'HJWN.HJWCellQ.Q2'](c); w1=w2=-1e300
        for x in states(A(c.hi),1):
            for a in (0,c.aup):
                if float(r2(x)-Q2)<=0: w1=max(w1,float(hp(A(a),x)/A(c.hi)-max(float(A(c.r1)),0)))
                if float(r2(x))>0:
                    l=(Q2/r2(x)).sqrt(); y=Rec(A=x.A,B=x.B,V0=x.V0,V2=x.V2,D4=x.D4*l,V4=x.V4*l); w2=max(w2,float((H(A(a),y)-(1-E[NS+'HJW.deltaH'])*(1-E[NS+'HJW.thetaH'])/2*Q2)/Q2))
        print('HJWCertN',nm,'box',w1,'radial',w2)
    print('cells: evaluations',n,'violations',bad)
def sweep():
    import re; import numu as N; from numu import Eu,Lu,ROOT,strip_comments,Fr
    txt=lambda n:[Fr(z) for z in re.findall(r'[-\d.e]+',re.search(r'def '+n+r' : List ℝ := \[(.*?)\]',strip_comments(open(ROOT+'LemmaU/NumUHairSweeps.lean',encoding='utf-8').read()),re.S)[1])]
    F=lambda n:Eu.get('CWFlow.Hairclip.Step3.LemmaU.NumUHair.'+n); W=Eu.get([z for z in Lu.d if z.split('.')[-1]=='WU'][0]); g=txt('uGrid'); Q=N.Q
    Eu.le=lambda o,a,b:{'≤':float(a)<=float(b),'<':float(a)<float(b)}[o]; import flint
    Eu.pr['max']=lambda x,y:(lambda u,v:u if bool(u>v) else v)(*[N.const(z) if isinstance(z,flint.arb_series) else Q(z) for z in(x,y)])
    for nm,f,l,T in (('inn',F('fInn'),'SWlist_inn','5.731717e-12'),('E',F('fE'),'SWlist_E','2.983111e-13'),('X',F('fX'),'SWlist_X','4.760586e-12'),('rs',lambda y:F('fRs')(Q(Fr('3.4276835e5')),y),'SWlist_rs','3.302128e-15')):
        G=txt(l); assert len(G)+1==len(g); r=0
        ys=[flint.arb(28)+flint.arb(28)*i/12 for i in range(13)]; fv=[N.const(f(y)) for y in ys]
        for i in list(range(0,len(G),37))+[len(G)-1]:
            for Y in (g[i],g[i+1]):
                for y,v in zip(ys,fv): r=max(r,float(v*N.const(W((y/Q(Y)).log()))/Q(G[i])))
        t=max(float(v*N.const(W((y/(Q(g[-1])*m)).log()))*flint.arb(m)**4/Q(Fr(T))) for m in (1,2,10**3,10**9) for y,v in zip(ys,fv))
        print('Sweep',nm,'entries',len(G),'max value/literal',r,'tail',t,flush=True)
def launch():
    import numu as N; from numu import Eu,QH; from fractions import Fraction as Fr; import flint
    c2=Eu.get([z for z in N.Lu.d if z.split('.')[-1]=='c2Fun'][0]); r=0
    for a,b,n in ((56,60,'c2_c56_60'),(150,159,'c2_c150_159'),(159,Fr(16867,100),'c2_c159_16867o100'),(220,253,'c2_c220_253')):
        r=max(r,max(float(N.const(c2(N.Q(u),N.Q(y)))/N.lit(QH,n)) for u in(a,b) for y in (28,40,56,60)))
    print('LaunchLink c2 corners max ratio',r)
def numu():
    import re, itertools, numu as N; from numu import Eu,QH,QO,rows,lit,Q; import flint
    A=flint.arb; ln=lambda z:A(z).log(); H='CWFlow.Hairclip.Step3.LemmaU.'; Eu.le=lambda o,a,b:{'≤':float(N.const(a) if isinstance(a,flint.arb_series) else a)<=float(N.const(b) if isinstance(b,flint.arb_series) else b)+1e-14,'<':float(N.const(a) if isinstance(a,flint.arb_series) else a)<float(N.const(b) if isinstance(b,flint.arb_series) else b)}[o]
    Eu.pr['max']=lambda x,y:(lambda u,v:u if bool(u>v) else v)(*[N.const(z) if isinstance(z,flint.arb_series) else Q(z) for z in(x,y)])
    inf=[A(0),A('0.01'),A('0.3'),A(1),A(3),A(20)]; sI=[ln(28)+(ln(56)-ln(28))*i/6 for i in range(7)]; e1=Eu.get([z for z in N.Lu.d if z.endswith('.ell1')][0])
    D={'WtDom':[(a,b) for a in [ln(28)+z for z in inf]+[ln(56)+z for z in inf] for b in [ln(56)+z for z in inf]],'InnerDomU':[(a,w) for a in sI for w in inf],'InnerDom':[(a,w,g) for a in sI for w in inf for g in (A(300000),A(640000))],
       'OuterDom':[(ln(253)+v+Q(e1)*i/6,w,g,v) for i in range(7) for w in inf for g in(A(300000),A(600000)) for v in inf]}
    for st,f,Qq in (('QLinkLR','CertRed/Structs.lean',QH),('QLinkOuter','LemmaU/QLinkOuter.lean',QO)):
        for nm,t in rows(f,st):
            m=re.match(r'PwLe (\(.*?\)|\w+) (WtDom|InnerDomU|InnerDom|OuterDom|\(.*\)) Q',t)
            if not m: print(st,nm,'not a PwLe field:',t[:60]); continue
            a=m[1].strip('()').split(); dm=m[2]
            if dm in D: pts=D[dm]
            else:
                l,h={'20':(A(-3)/20,A(3)/20),'100':(A(-11)/100,A(11)/100),'28':(A(28),A(350)),'10':(A(1)/10**12,A(1)/10)}[re.search(r'/ (20|100)\)\)$|Icc (28) |/ (10)\)\)$',dm).group(1) or ('28' if '28' in dm else '10')]; pts=[l+(h-l)*i/12 for i in range(13)]
            c=[i for i in N.Lu.d if i.split('.')[-1]==a[0]]; f=Eu.get(c[0]); ex=[int(z) if z.isdigit() else Eu.get([i for i in N.Lu.d if i.split('.')[-1]==z][0]) for z in a[1:]]
            if a[0]=='kCprime':       # (DopSub 4)^[j] is iterated by hand, same composition
                fl=N.L_('DopSub')(2,N.L_('DopSub')(3,N.L_('PhiF')))
                for _ in range(ex[0]): fl=(lambda g:N.L_('DopSub')(4,g))(fl)
                ex=[]; f=lambda u,fl=fl:abs(N.const(fl(N.ser(u,1))))/u
            L=float(lit(Qq,nm)); r=-1e300; at=None; bad=0
            for p in pts:
                try: v=N.const(f(*ex,p)) if not isinstance(p,tuple) else N.const(f(*ex,p))
                except Exception as x: at=type(x).__name__+str(x)[:80]; bad+=1; continue
                q=float(v)/L
                if not math.isfinite(q): bad+=1
                elif q>r: r=q; at=[float(z) for z in (p if isinstance(p,tuple) else (p,))]
            print(st,nm,'points',len(pts),'max ratio %.12f'%r,'not evaluated',bad,'VIOLATION' if r>1 else '',at if r>.999999 or bad else '',flush=True)
def nl0():
    import nl0 as M, inspect
    src=inspect.getsource(M.selftest0); old="x=arb('3.3'); al=arb('4e-4'); z0,z1=arb('0.013'),arb('-0.017')"; assert old in src
    for x in os.environ.get('XS','0.01 0.5 20 28.7 31.2').split():
        for al in ('5e-4','-5e-4'):
            for z0,z1 in (('0.02','-0.02'),('-0.02','-0.02'),('0','0')):
                exec(src.replace(old,"x=arb('%s'); al=arb('%s'); z0,z1=arb('%s'),arb('%s')"%(x,al,z0,z1)),M.__dict__)
                try: M.selftest(); r='literal QR/Lam = program'
                except Exception as e: r=type(e).__name__+' '+str(e)[:80]
                M.ctx.prec=160; print('nl0 x=%s al=%s z=(%s,%s): %s'%(x,al,z0,z1,r),flush=True)
def nd1():
    import nd1 as N; from nd1 import Q,Fr,const,ser,ctx; import re; from flint import arb; pts={}
    class RR:
        def row(s,*a,**k): pass
    N.R=RR(); cur=[None]
    def test(nm,f,l,a=0,b=1,both=False):
        r=-1e300; at=None; bad=[]
        T=[Fr(a),Fr(b)]+[Fr(a)+(Fr(b)-a)*z for z in (Fr(4,5),Fr(4,5)-Fr(1,10**9),Fr(4,5)+Fr(1,10**9),Fr(1,2),Fr(1,10**9),1-Fr(1,10**9),Fr(1,3),Fr(2,3),Fr(1,5),Fr(9,10))]
        N.AM[0]=None
        for t in T:
            try: v=float(const(f(ser(Q(t),1))))
            except Exception as e: bad.append((float(t),type(e).__name__)); continue
            v=abs(v) if both else v
            if v!=v: bad.append((float(t),'nan'))
            elif v>r: r=v; at=float(t)
        L=float(Q(l)); print('nd1',nm,'max ratio %.12f at %s'%(r/L if L else r,at),'VIOLATION' if r>L*(1+1e-14) else '','not evaluated %s'%bad if bad else '',flush=True)
    N.sup01=lambda nm,f,l,a=0,b=1,n_=40,both=False:test(nm,f,l,a,b,both)
    N.forc=lambda *a:None; N.sliver=lambda *a:None
    N.run('SAD1/NumD1.lean','CWFlow.Hairclip.Step3.SA.D1.NumD1','z'); N.run('SAD1/NumD1L2.lean','CWFlow.Hairclip.Step3.SA.D1.NumD1L2','z')
    # negative control: the sliver clause G0 as typed, c free
    for c in (Fr(22490776505,10**10),Fr(26),Fr(43),Fr(44),Fr(45),Fr(46),Fr(1000)):
        z=N.zeta(Q(14+c)); z=arb(0) if c+14>=60 else z; v=abs((1/z if bool(z!=0) else arb(0))-1); print('sliver G0 sigma=14 c=%s value %.4g bound 1.954e-14 %s'%(float(c),float(v),'VIOLATION' if float(v)>1.96e-14 else 'ok'))
def prof():
    import cert1 as C, inspect; from cert1 import Fr,arb; rows={}
    src=inspect.getsource(C.main); out=[]
    def cap(f,g,l,a,sense,nm):
        r=-1e300
        for u,v in (g[0],g[-1],g[len(g)//2]):
            for x in (u,v):
                y=C.const(f(C.ser(C.Q(x) if isinstance(x,(int,Fr)) else x,1))); y=float(abs(y)) if a else float(y); r=max(r,sense*y)
        L=float(C.Q(l)); print('cert1',nm,'cells',len(g),'domain [%.6f,%.6f]'%(float(C.Q(g[0][0])),float(C.Q(g[-1][1]))),'extreme value %.6g bound %.6g'%(sense*r,L),'VIOLATION' if r>sense*L+1e-15*abs(L) else '',flush=True)
    C.ub=lambda nm,f,g,l,a=False:cap(f,g,l,a,1,nm); C.lb=lambda nm,f,g,l:cap(f,g,l,False,-1,nm)
    def sa(nm,T,g,l,pre=None): cap(lambda x:sum((abs(C.const(q))*abs(C.const(f(x))) for q,f in T),arb(0))*(abs(C.const(pre(x))) if pre else 1),g,l,True,1,nm)
    C.sumabs=sa
    class RR:
        def row(s,nm,lo,hi,l=None,**k): print('row',nm,None if lo is None else float(lo),None if hi is None else float(hi),None if l is None else float(C.Q(l)))
        def done(s): pass
    C.R=RR(); C.main()
def chart():
    import chart as C, inspect
    src=inspect.getsource(C.selftest); a="for s0 in (3,16,30):"; b="ce=Cell(J(x),J(arb('1e-3')),J(arb('0.3')),J(arb('0.05')),J(arb('-0.2')))"; assert a in src and b in src
    C.sig_=C.sig; ws=2.0**-19
    for sg,al,w0,w1,w2 in ((14-ws,'1.5e-4','.5','.0153','.0111'),(14-ws,'-1.5e-4','-.5','-.0153','-.0111'),(28+ws,'1.5e-4','-.5','.0153','-.0111'),(28,'0','0','0','0'),(32,'1.5e-4','.5','.02','.01875'),(60,'-1.5e-4','.5','-.02','.0193548'),(54.75,'2.5e-4','.5','.0153','.0109589'),(57.76,'-2.5e-4','-.5','.0153','-.0109589')):
        exec(src.replace(a,"for s0 in (arb(%r)-sig-arb(1)/7,):"%sg).replace(b,"ce=Cell(J(x),J(arb('%s')),J(arb('%s')),J(arb('%s')),J(arb('%s')))"%(al,w0,w1,w2)),C.__dict__)
        try: C.selftest(); r='literal chart derivation = program'
        except Exception as e: r=type(e).__name__+' '+str(e)[:120]
        print('chart sigma=%s al=%s w=(%s,%s,%s): %s'%(sg,al,w0,w1,w2,r),flush=True)
for t in sys.argv[1:]: globals()[t]()
