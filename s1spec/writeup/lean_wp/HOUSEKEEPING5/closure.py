import os,re,subprocess,sys
R='/mnt/c/Users/micahw/agents/lean/CWFlow/'
tracked=set(subprocess.run(['git','-C',R,'ls-files'],capture_output=True,text=True).stdout.split())
cand=[l.split()[1] for l in open('snapcheck.txt') if l.startswith('OK ')]
cset=set(cand)
bad=[]; ext=set()
for f in cand:
    for line in open(R+f,encoding='utf-8'):
        m=re.match(r'\s*import\s+(.*)',line)
        if not m: continue
        for mod in m.group(1).split():
            if not (mod.startswith('CWFlow') or mod.startswith('HairclipGlue')): ext.add(mod.split('.')[0]); continue
            p=mod.replace('.','/')+'.lean'
            if p.startswith('HairclipGlue'): p='CWFlow/'+p if not os.path.exists(R+p) else p
            if not os.path.exists(R+p): bad.append((f,mod,'MISSING')); continue
            if p not in tracked and p not in cset: bad.append((f,mod,'UNCOMMITTED'))
print('candidates',len(cand)); print('external roots',sorted(ext))
for b in bad: print('BAD',*b)
print('bad',len(bad))
open('new_files.txt','w').write('\n'.join(sorted(cand))+'\n')
