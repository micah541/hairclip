"""makes pilot.py = drive.py with loose target, no rates, no error chain. Every replacement must occur exactly once."""
import os
D=os.path.dirname(os.path.abspath(__file__)); t=open(D+'/../../P1X/scripts/drive.py').read()
def rep(a,b):
    global t; assert t.count(a)==1,(t.count(a),a); t=t.replace(a,b)
rep("tgt=frac*max(allow(s0),A or 0.)","tgt=frac*allow(s0)")
rep("try: rt,hint,cur=rateall(C,hf,G,Qg,hint=hi,first=max(0,st.get('cur',0)-(i%4==0)),log=log); break","try: rt,hint,cur=[(.3*T[0]**4,0,0.,0.)]*(G*Qg),None,0; break")
rep("for q in range(Q): N=find(A,Y,T,rt[q][0],hq,r[0],r[3],sh); A,Y,sh=N['A1'],N['Q1'],N['s']; N.pop('T'); Ns.append(N)","for q in range(Q): Ns.append(dict(A0=0.,A1=1e-60,Q0=0.,Q1=1e-30,Lam=1.,L=1.,s=[0.]*5))")
rep("tgn=frac*max(allow(s0+h),A)","tgn=frac*allow(s0+h)")
rep("while mh/G>.7: G*=2","mh=0.")
rep("'drive.py' in open","'pilot.py' in open")
rep("except (Stop,ArithmeticError,AssertionError) as e: open","except (Stop,ArithmeticError,AssertionError) as e: import traceback; traceback.print_exc(); open")
rep("((abs(fin(c))*arb(n+1)**p)**2 for n,c in enumerate(v))","((arb(fin(c).abs_upper())*arb(n+1)**p)**2 for n,c in enumerate(v))")   # proposed patch F-A
open(D+'/pilot.py','w').write(t)
