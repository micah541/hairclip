import os,shutil,subprocess,re,json
S='/tmp/claude-1000/s/232534144914/scratchpad'; L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; D=S+'/ic3'
shutil.rmtree(D,ignore_errors=True); shutil.copytree(S+'/ic2/scripts',D+'/scripts'); os.mkdir(D+'/out'); shutil.copy(S+'/ic2/out_ref/SUMMARY.json',D+'/out/')
import sys; sys.path.insert(0,D+'/scripts'); import litcheck
for f in litcheck.DEFS: os.makedirs(os.path.dirname(D+'/lean/'+f),exist_ok=True); shutil.copy(L+f,D+'/lean/'+f)
p=D+'/scripts/leanx.py'; t=open(p).read(); t2=re.sub(r"^ROOT *= *.*$",'ROOT=%r'%(D+'/lean/'),t,flags=re.M); assert t2!=t; open(p,'w').write(t2)
run=lambda *a:subprocess.run(['nice','python3','-I','-B',D+'/scripts/litcheck.py',*a],capture_output=True,text=True)
print('unperturbed',[l[:60] for l in run().stdout.splitlines()])
def pert(f,a,b):
    s=open(D+'/lean/'+f).read(); assert a in s,(f,a); open(D+'/lean/'+f,'w').write(s.replace(a,b,1)); shutil.copy(D+'/scripts/lean_snapshot.json',D+'/snap')
    r=run(); print(f,a,'->',b,'| with old snapshot:',[l.split()[0] for l in r.stdout.splitlines()],end=' '); run('--write'); r=run(); print('| after --write:',[l[:140] for l in r.stdout.splitlines()],r.stderr[-200:]); shutil.copy(D+'/snap',D+'/scripts/lean_snapshot.json'); open(D+'/lean/'+f,'w').write(s)

pert('F3Def/Def.lean','2884857583980813 / 28','2884857583980814 / 28')

pert('SAD1/ChartTrue.lean','22490776505754 / 10','22490776505755 / 10')
