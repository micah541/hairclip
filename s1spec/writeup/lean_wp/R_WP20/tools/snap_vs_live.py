#!/usr/bin/env python3
"""snapshot = live check for E02S (latest snapshot R > Q > P > S2) + Cells/E02SLink."""
import hashlib, os, sys
WP='/home/claude/s1spec/writeup/lean_wp'
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
def h(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()
bad=0
for f in sorted(os.listdir(L+'/E02S')):
    if not f.endswith('.lean'): continue
    hl=h(L+'/E02S/'+f); src=None
    for d in ['WP20R','WP20Q','WP20P','WP20S2']:
        p=f'{WP}/{d}/snap/{f}'
        if os.path.exists(p): src=d; break
    if src is None: print('NOSNAP',f); bad+=1; continue
    ok = h(p)==hl
    bad += (not ok)
    print(('OK  ' if ok else 'DIFF'), f, src, hl[:12])
p=f'{WP}/WP20Q/snap/E02SLink.lean'
ok=h(p)==h(L+'/Cells/E02SLink.lean'); bad+=(not ok)
print(('OK  ' if ok else 'DIFF'),'Cells/E02SLink.lean WP20Q',h(L+'/Cells/E02SLink.lean')[:12])
print('BAD',bad); sys.exit(bad!=0)
