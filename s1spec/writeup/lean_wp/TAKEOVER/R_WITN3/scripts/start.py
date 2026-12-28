"""StartCert (P2W3/Start.lean) at sample points, own transcription. Values: balls (prec 192); suprema only sampled."""
import sys,json,re,random; sys.path.insert(0,__file__.rsplit('/',1)[0])
from lb import *
R=T+'WITN3/out/c7b_run1.json'; d=json.load(open(R)); C=d['data']
txt=open('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/Cert4Split/End96Data.lean').read(); M=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\(\s*(\d+),\s*(-?\d+),\s*(-?\d+)\)',txt)]
ck=json.load(open('/home/claude/s1spec/step4/t3/p1/ckpt/slab_00096.json'))['xbar']; nz={i+1:(int(v[0]),int(v[1])) for i,v in enumerate(ck) if int(v[0])}
same=len(M)==2800 and {n:Fr(m)*Fr(2)**e for n,m,e in M}=={n:Fr(m)*Fr(2)**e for n,(m,e) in nz.items()}
ql=lambda nm:Fr(re.search('def %s : ℚ := ([0-9 /]+)'%nm,txt).group(1).replace(' ','')); Llo,Lhi=FR(ql('L96_lo_q')),FR(ql('L96_hi_q'))
B=Base(2,arb(982986695892350)/arb(2)**50); l,lam=B.l,B.lam; a0=2*arb.pi()*lam/Llo; o=dict(modes_equal_ckpt=same)
o['lam_room']=str((Q(5246,100000)/lam).str(12)); o['l1_room']=(461/l).str(12); o['len']=[(abs(L/(2*lam)-l)/l).str(5) for L in (Llo,Lhi)]
n=max(m[0] for m in M); cf={j:[arb(0)]*(n+1) for j in (0,4)}
for k,m,e in M:
    c=arb(m)*arb(2)**e
    for j in (0,4): cf[j][k]=c*arb(k)**j
pl={j:arb_poly(cf[j]) for j in (0,4)}
def CE(j,x):
    al=arb.pi()+a0*x; z=acb(al.cos(),al.sin()); return -((a0*x if j==0 else 0)+a0**j*pl[j](z).imag)      # sin(n al + 2 pi) = sin(n al)
random.seed(5); x=Fr(0); r0=r4=0.; bad=0; ends=[]; top=[]
xs=[Fr(0)]
for c in C: x+=Fr(c['dx']); xs.append(x)
o['end_minus_1.9l']=(FR(xs[-1])-Q(19,10)*l).str(5)
w0r=w4r=9e9; T0=T4=arb(0); step=int(sys.argv[1]) if len(sys.argv)>1 else 1
for k,c in enumerate(C):
    a,b=FR(xs[k]),FR(xs[k+1]); f=FR
    va=w(a)*cz(l,a)**2 if k<len(C) else 0; v4=w(a)*sg(b)**4*cz(l,a)**8; T0+=va*(b-a); T4+=v4*(b-a)
    # the stored V are evaluated at the true end (within 1e-10 of a)
    for nm,v in (('V0',va),('V4',v4)):
        if float(v)>1e-40:
            q=float(f(c[nm])/v)
            if nm=='V0': w0r=min(w0r,q)
            else: w4r=min(w4r,q)
    if k%step: continue
    for t in (random.random()*.04+.003,random.random(),1-.003-random.random()*.04):
        y=a+(b-a)*arb(t)
        if float(y)>1.9*float(l): continue
        e0=abs(CE(0,y)-B.rf(0,y)); e4=abs(CE(4,y)-B.rf(4,y)); q0,q4=float(e0/f(c['S0'])),float(e4/f(c['S4'])); r0,r4=max(r0,q0),max(r4,q4); bad+=q0>1 or q4>1
        if q0>1 or q4>1: top.append((k,t,q0,q4))
o.update(samples_bad=bad,max_ratio_S0=r0,max_ratio_S4=r4,min_V0_over=w0r,min_V4_over=w4r,t0_own=float(T0.sqrt()),t4_own=float(T4.sqrt()),bad=top[:5])
S=lambda g:sum(g(c,xs[k+1]) for k,c in enumerate(C)); F_=Fr
o['rooms_exact']=dict(c0=float(F_('7e-16')**2/S(lambda c,x1:F_(c['V0'])*(F_(c['S0'])+F_('1e-16')*x1)**2*F_(c['dx']))),t0=float(F_('1.75')**2/S(lambda c,x1:F_(c['V0'])*F_(c['dx']))),c4=float(F_('5e-9')**2/S(lambda c,x1:F_(c['V4'])*(F_(c['S4'])+F_('1e-13'))**2*F_(c['dx']))),t4=float(F_(48000)**2/S(lambda c,x1:F_(c['V4'])*F_(c['dx']))))
print(json.dumps(o,indent=0)); json.dump(o,open(T+'R_WITN3/out/start.json','w'),indent=0)
