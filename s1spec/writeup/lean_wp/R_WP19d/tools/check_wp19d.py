#!/usr/bin/env python3
"""R_WP19d hygiene checks (read-only). usage: check_wp19d.py > check_wp19d.out"""
import hashlib, re, subprocess, os, glob, sys
W='/home/claude/s1spec/writeup/lean_wp'; R='/mnt/c/Users/micahw/agents/lean/CWFlow'
SN=W+'/WP19d/snap'; LG=W+'/WP19d/logs'
files={'ContSetMod':'CWFlow/Hairclip/U1P/ContSetMod.lean','RayUnique':'CWFlow/Hairclip/U1P/RayUnique.lean',
 'RayFamily':'CWFlow/Hairclip/U1P/RayFamily.lean','RayBase':'CWFlow/Hairclip/U1P/RayBase.lean',
 'U1D':'CWFlow/Hairclip/U1P/U1D.lean','U1DBridge':'CWFlow/Hairclip/U1P/U1DBridge.lean',
 'SymInst':'CWFlow/HairclipGlue/SymInst.lean'}
sha=lambda p: hashlib.sha256(open(p,'rb').read()).hexdigest()
ok=True
def line(tag,res,msg):
    global ok
    if not res: ok=False
    print(('PASS' if res else 'FAIL'),tag,msg)
sums=dict((l.split()[1],l.split()[0]) for l in open(SN+'/SHA256SUMS'))
std='[propext, Classical.choice, Quot.sound]'
forb=re.compile(r'\b(sorry|admit|native_decide|implemented_by|maxHeartbeats|unsafe|extern|opaque|csimp|ofReduceBool|axiom)\b')
nguard=0
for k,rel in files.items():
    s=sha(SN+'/'+k+'.lean'); l=sha(R+'/'+rel)
    line('1a',s==l==sums[k+'.lean'],f'{k}: snap=live=SHA256SUMS {s[:12]}')
    # last log
    pre='raw_HairclipGlue_SymInst' if k=='SymInst' else 'raw_U1P_'+k
    logs=sorted(glob.glob(f'{LG}/{pre}_*.log'),key=lambda p:int(p.rsplit('_',1)[1][:-4]))
    t=open(logs[-1]).read()
    hs=re.findall(r'sha256(?: at end)?=([0-9a-f]{64})',t)
    line('1b',len(hs)>=2 and all(h==s for h in hs) and 'rc=0 killed=False' in t and not re.search(r'\berror\b',t),
         f'{k}: final log {os.path.basename(logs[-1])} start/end hash = snapshot, rc=0, no error; warnings={t.count("warning:")}')
    src=open(SN+'/'+k+'.lean').read()
    # strip comments for token scan
    code=re.sub(r'/-.*?-/','',src,flags=re.S); code=re.sub(r'--.*','',code)
    hits=[m.group(0) for m in forb.finditer(code)]
    # '#print axioms' is allowed
    hits=[h for h in hits if h!='axiom']+re.findall(r'^\s*axiom\b',code,flags=re.M)
    line('2a',not hits,f'{k}: forbidden tokens {hits}')
    other=re.findall(r'^\s*(notation|macro|attribute|instance|set_option\s+(?!pp\.parens)\S+|local\s+\S+)',code,flags=re.M)
    line('2b',not other,f'{k}: notation/macro/attribute/instance/set_option: {other}')
    # guards
    pa=re.findall(r'^(.*)#print axioms (\S+)',src,flags=re.M)
    g=re.findall(r"/-- info: '(\S+)' depends on axioms: (\[[^\]]*\]) -/\n#guard_msgs in #print axioms (\S+)",src)
    good=len(pa)==len(g) and all(a[1]==std and a[0].endswith('.'+a[2]) for a in g)
    nguard+=len(g)
    line('3',good,f'{k}: {len(g)} axiom guards, all standard, names matched; unguarded #print axioms: {len(pa)-len(g)}')
print('total guards',nguard)
# literal theorem type
u=open(SN+'/U1D.lean').read()
line('4a','theorem U1d_holds : U1d_statement := by' in u,'U1d_holds has literal type U1d_statement')
b=open(SN+'/U1DBridge.lean').read(); h=open(R+'/CWFlow/Hairclip/SAD1/HypT.lean').read()
norm=lambda s: re.sub(r'\s+',' ',s)
tgt='ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) (Icc B.τ₁ τ\' ×ˢ Icc (Real.log 14) (Real.log 700))'
line('4b',('smooth : '+tgt) in norm(h) and tgt in norm(b),'SAHypT.smooth type string = conclusion of sa_smooth_of_U1d')
# committed files unchanged
out=subprocess.run(['git','-C',R,'status','--porcelain','--','CWFlow/Hairclip','CWFlow/HairclipGlue','CWFlow/Curve'],capture_output=True,text=True).stdout
mod=[l for l in out.splitlines() if not l.startswith('??')]
line('5a',not mod,f'tracked files under Hairclip/, HairclipGlue/, Curve/ unmodified vs HEAD; modified={mod}; untracked={[l[3:] for l in out.splitlines() if l.startswith("??")]}')
head=subprocess.run(['git','-C',R,'rev-parse','--short','HEAD'],capture_output=True,text=True).stdout.strip()
line('5b',head=='090371e','HEAD='+head)
# shadowing: new defs do not redefine committed names
names=set()
for k in files:
    names|=set(re.findall(r'^(?:theorem|def|structure|lemma|abbrev)\s+([^\s({\[:]+)',open(SN+'/'+k+'.lean').read(),flags=re.M))
clash=[]
allf=subprocess.run(['git','-C',R,'ls-files','CWFlow/Hairclip'],capture_output=True,text=True).stdout.split()
live=allf+[os.path.relpath(p,R) for p in glob.glob(R+'/CWFlow/Hairclip/U1P/*.lean')]
for rel in live:
    if os.path.basename(rel)[:-5] in files and '/U1P/' in rel: continue
    t=open(R+'/'+rel,errors='replace').read()
    if 'namespace CWFlow.Hairclip.U1P' not in t and 'namespace U1P' not in t: continue
    for n in re.findall(r'^(?:theorem|def|structure|lemma|abbrev)\s+([^\s({\[:]+)',t,flags=re.M):
        if n in names: clash.append((rel,n))
line('6',not clash,f'{len(names)} new names; clashes with other U1P-namespace decls: {clash}')
# import order: each U1P import's final compile ended before importer's started

# import freshness: every untracked CWFlow import (transitively) has source mtime before the importer's final compile start
import datetime
def imports(rel):
    t=open(R+'/'+rel,errors='replace').read()
    return [m.replace('.','/')+'.lean' for m in re.findall(r'^import (CWFlow\.\S+|CWFlow/\S+)',t,flags=re.M)]
tracked=set(subprocess.run(['git','-C',R,'ls-files','CWFlow'],capture_output=True,text=True).stdout.split())
for k,rel in files.items():
    pre='raw_HairclipGlue_SymInst' if k=='SymInst' else 'raw_U1P_'+k
    logs=sorted(glob.glob(f'{LG}/{pre}_*.log'),key=lambda p:int(p.rsplit('_',1)[1][:-4]))
    t0=datetime.datetime.fromisoformat(open(logs[-1]).readline().split()[1]).timestamp()
    seen=set(); st=imports(rel); late=[]; nun=0
    while st:
        r=st.pop()
        if r in seen: continue
        seen.add(r)
        if not os.path.exists(R+'/'+r): late.append((r,'missing')); continue
        if r not in tracked:
            nun+=1
            if os.path.getmtime(R+'/'+r)>t0: late.append((r,'newer'))
        st+=imports(r)
    line('7',not late,f'{k}: {len(seen)} CWFlow imports in closure, {nun} untracked, all sources older than final compile start; late={late}')
print('OVERALL','PASS' if ok else 'FAIL')
