import hashlib,os,sys
R='/mnt/c/Users/micahw/agents/lean/CWFlow/'
W='/home/claude/s1spec/writeup/lean_wp/'
snaps=['WP19/snap','WP19/snap2','WP19/snap3','WP19d/snap','WP19e/snap']
h=lambda p:hashlib.sha256(open(p,'rb').read()).hexdigest()
latest={}
for s in snaps:
    for f in sorted(os.listdir(W+s)):
        if f.endswith('.lean'): latest.setdefault(f,[]).append(s)
live=['CWFlow/Hairclip/U1P/'+f for f in sorted(os.listdir(R+'CWFlow/Hairclip/U1P'))]+['CWFlow/HairclipGlue/SymInst.lean']
bad=0
for p in live:
    b=os.path.basename(p)
    if b not in latest: print('NOSNAP',p); bad+=1; continue
    s=latest[b][-1]; ok=h(R+p)==h(W+s+'/'+b)
    print('OK ' if ok else 'MISMATCH',p,s,'(also '+','.join(latest[b][:-1])+')' if len(latest[b])>1 else '')
    bad+= not ok
# Cells
S=W+'WP22S/snap_final2/'
for f in sorted(os.listdir(S)):
    if not f.endswith('.lean'): continue
    p='CWFlow/Hairclip/Cells/'+f
    ok=h(R+p)==h(S+f)
    tag='OK ' if ok else 'MISMATCH'
    if f=='E02SLink.lean': tag='EXCL-'+tag.strip()
    else: bad+= not ok
    print(tag,p,'WP22S/snap_final2')
print('live U1P count',len(live)-1,'bad',bad)
