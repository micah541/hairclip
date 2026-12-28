"""my R_WITN5 scripts -> round 4 tables, base = exact D of dx.py; explicit replacements, each must hit"""
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; I=T+'R_WITN5/scripts/'; O=T+'R_WITN6/scripts/'
def mk(src,dst,rep):
    s=open(I+src).read()
    for a,b,n in rep: assert s.count(a)==n,(dst,a[:90],s.count(a)); s=s.replace(a,b)
    open(O+dst,'w').write(s)
mk('lb.py','lb.py',[("ctx.prec=320; B=common.base(i); mm=lambda p:arb_poly([c.mid() for c in p.coeffs()]); B.Y=[mm(p) for p in B.Y]; B.ell=mm(B.ell); B.lnlam=mm(B.lnlam); ctx.prec=320; D=lean_link.lean_data(B);",
 "ctx.prec=320; X_=dx.exact(i); vec=lambda v:(lambda r:arb(v[r])); D=types.SimpleNamespace(nC=len(X_['C']),tk=lambda j:arb(dx.TK[j]),C=lambda j:arb(X_['C'][j]),K0=arb(dx.dq(1.5398206378719341)),lc=vec(X_['lc']),gc=vec(X_['gc']),nd=lambda j:lambda m:vec(X_['nd'][j,m]),bb=lambda e:lambda k:vec(X_['bb'][e,k]));",1),
 ("import sys,json\n","import sys,json,types\n",1),("import common, lean_link; sys.argv=_a","sys.path.insert(0,'%s'); import dx; sys.argv=_a"%O,1)])
import shutil; 
for f in ('s1.py','chain.py'): shutil.copy(I+f,O+f)
P5='R_WITN5/scripts/';P6='R_WITN6/scripts/'
mk('tipg.py','tiph.py',[(P5,P6,1),("T+'WITN3/out/c6tipG_table.json'","T+TFILE",2),("import sys; sys.path","import sys; TFILE='WITN3/out/c6tipH_table.json' if sys.argv[1:2]!=['neg'] else 'R_WITN6/tmp/negtip.json'; sys.argv=[sys.argv[0]]+[a for a in sys.argv[1:] if a!='neg']; sys.path",1),
 ("c6U_table.json","c6UH_table.json",1),("T+'R_WITN5/out/tipg%s.json'%(","T+'R_WITN6/out/'+('neg_' if 'neg' in TFILE else '')+'tiph%s.json'%(",1),
 ("sx,tb=G_('sx'),G_('tb'); dd=[G_('dd.%d'%i) for i in range(3)]; Pv","tb=G_('tb'); dd=[D[i]+ej[i] for i in range(3)]; Pv",1),
 ("    le('sx',ep*Lp,(mc-ej[0])*sx,c)\n    for i in range(3): le('dd',D[i]+K[i]*sx+ej[i],dd[i],c)\n","",1),
 ("le('P3',Du+(ep_+(ms+ej[0])*sx/Lm),Pv[3],c)","le('P3',Du,Pv[3],c)",1),
 ("if not CH.inJ(c,Xa-A_(sx),Xb_+A_(sx))","if not CH.inJ(c,Xa,Xb_)",1),
 ("; le('sxlo',A_(xl),Xa-A_(sx),c); le('sxhi',Xb_+A_(sx),A_(xh),c)","",1),
 ("bx=[v+z1*(A_(P_)+d_) for v,P_,d_ in zip(bx,Pv,DL)]","bx=[v+z1*A_(P_) for v,P_ in zip(bx,Pv)]",1)])
s=open(O+'tiph.py').read(); a=s.index("    # LamE.foot by the table polynomials"); b=s.index("    # BoxG, lamB: pieces")
new='''    # LamH.tb, LamH.val: explicit functions of s at the printed X, V; all q in the cube (balls QB).  Own series of order M=20 at m with the M-th coefficient on the cell, 16 pieces.
    le('tb',supP(tm,tI,aA-mA,bA-mA,r),A_(tb),c)
    def dj(s,j,N): return arb_series([s[i+j]*perm(i+j,j) for i in range(N)],N)
    MO=14; tr=lambda s,N:arb_series([s[i] for i in range(N)],N); val=[]
    for x,t_,v,pr,s0_,N in ((Xm,tm,Vm,prof[0],mA,MO),(XI,tI,VI,prof[1],I,MO+1)):
        x,t_,v=tr(x,N),tr(t_,N),tr(v,N); pr=[tr(z,N) for z in pr]; f=UJ(pr[0],pr[1],pr[2],t_,CH.ths(c,x,1)*QB[1],CH.ths(c,x,2)*(QB[1]*QB[1]),v); s4=arb_series([s0_,1],N+4); ps4,h4=sb.psi3(s4),sb.h2(s4)
        val.append([f[j]-dj(ps4,j,N)*QB[2]-dj(h4,j,N)*(QB[2]*QB[2]) for j in range(4)])
    hz=up(bA-aA)*Q(1000001,2000000*16)
    for j in range(4):
        dq=arb_poly([val[0][j][i] for i in range(MO)]); v=arb(0)
        for z in range(16): v=v.max(sum((up(y)*hz**i for i,y in enumerate(dq(arb_poly([aA-mA+(bA-aA)*Q(2*z+1,32),1])).coeffs())),arb(0)).upper())
        v+=up(val[1][j][MO])*r**MO; W0r[j]=max(W0r[j],float(v/A_(W0[j]))); le('W0',v,A_(W0[j]),c)
'''
s=s[:a]+new+s[b:]; open(O+'tiph.py','w').write(s)
mk('raycylg.py','raycylh.py',[(P5,P6,1),("c6U_table.json","c6UH_table.json",2),("c6cylG_table","c6cylH_table",2),("c6rayG_table.json'); X0","c6rayH_table.json') if not NEG else json.load(open(T+'R_WITN6/tmp/negray.json')); X0",1),("c6rayG_table","c6rayH_table",1),("c6tipG_table","c6tipH_table",1),("import sys; sys.path","import sys; NEG=sys.argv[1:2]==['neg']; sys.path",1),("T+'R_WITN5/out/raycylg.json'","T+'R_WITN6/out/%sraycylh.json'%('neg_' if NEG else '')",1)])
mk('c7g.py','c7h.py',[(P5,P6,1),("c7G_table.json","c7H_table.json",3),("R_WITN5/out/c7g","R_WITN6/out/c7h",1)])
