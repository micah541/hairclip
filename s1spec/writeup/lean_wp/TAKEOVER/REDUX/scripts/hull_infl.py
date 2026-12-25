"""REDUX item 3: rerun of step-4 programs with the stored S1 HULL columns replaced by an enlarged hull (+- INF in every component, and the
remainder of state() too), because those columns do not cover the true profile by up to 3.6e-8 (s4prof).  Text of the program unchanged except
its output path; proof tree read only.   args: INF h1|boot|tau1 [program args]"""
import sys,os,json,re
INF=sys.argv[1]; what=sys.argv[2]; rest=sys.argv[3:]
P='/home/claude/s1spec/step4/p2/'; OUT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','out','infl_%s_%s%s.json'%(what,INF,''.join('_'+a for a in rest)))
os.environ['COHERENT']='1' if what=='h1' else os.environ.get('COHERENT','')
if what=='h1': os.environ['S1PROF']='/home/claude/s1_tight/ext_tip/prof_tip.txt'; os.environ['S1TT']='10.249077651120778,10.249077651121361'
if not os.environ['COHERENT']: del os.environ['COHERENT']
sys.path.insert(0,P+'t9h'); sys.path.insert(0,'/home/claude/s1spec/step3'); 
# guard: any attempt to open a file for writing outside REDUX/out, to delete, rename or start a process stops the program
_ok=os.path.realpath(os.path.dirname(OUT))+os.sep
def _hook(ev,a):
    if ev=='open':
        md,fl=a[1],a[2]; wr=(isinstance(md,str) and any(c in md for c in 'wax+')) or (isinstance(fl,int) and fl&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND))
        if wr and not (isinstance(a[0],str) and os.path.realpath(a[0]).startswith(_ok)): raise PermissionError('write outside REDUX/out: %r'%(a[0],))
    elif ev in ('os.remove','os.rename','os.rmdir','os.mkdir','os.truncate','os.link','os.symlink','os.system','os.posix_spawn','os.exec','os.fork','subprocess.Popen','shutil.rmtree','shutil.move','shutil.copyfile'): raise PermissionError(ev)
sys.addaudithook(_hook)
import s1chart2
from flint import arb
e=arb(0,arb(INF).upper()); n=[0]
iv0=s1chart2.iv
# hull entries are iv([r[13+..],r[14+..]]); centres iv([r[3+..],..]).  patch row(): widen the hull columns of the returned row
import math
row0=s1chart2.S1.row; I_=float(INF)
def row(self,tau):
    r=list(row0(self,tau)); n[0]+=1
    for j in range(5): r[13+2*j]=math.nextafter(r[13+2*j]-I_,-math.inf); r[14+2*j]=math.nextafter(r[14+2*j]+I_,math.inf)
    return r
s1chart2.S1.row=row
f={'h1':'t9h/h1.py','boot':'v38/GS_boot_v4c_v38.py','tau1':'v38/GS_tau1_v38.py'}[what]
src=open(P+f).read(); m=re.findall(r"open\((f?'/home/claude/s1spec/step4/p2/out[^\n]*), 'w'\)",src); assert len(m)==1,m
src=src.replace("open("+m[0]+", 'w')","open(__OUT__, 'w')")
sys.argv=[P+f]+rest; exec(compile(src,P+f,'exec'),{'__name__':'__main__','__file__':P+f,'__OUT__':OUT})
print('hull rows widened',n[0],OUT)
