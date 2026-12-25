#!/usr/bin/env bash
# draft.sh X Y ... : concatenates the files (imports merged) into P2T/Draft.lean for one checking run; line map in raw/Draft.map
cd /mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2T; T=/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2T
python3 -I -B - "$@" <<'P'
import sys
fs=sys.argv[1:]; imps=[]; body=[]
for f in fs:
    L=open(f+'.lean',encoding='utf-8').read().split('\n')
    for l in L:
        if l.startswith('import '):
            m=l.split()[1]
            if m not in imps and m.split('.')[-1] not in [x for x in fs if m=='CWFlow.Hairclip.P2T.'+x]: imps.append(m)
    k=max([i for i,l in enumerate(L) if l.startswith('import ')])+1
    body.append((f,k,L[k:]))
out=['import '+m for m in imps]; mp=[]
for f,k,b in body:
    mp.append(f"{f} {len(out)+1} {k+1}"); out+=b
open('Draft.lean','w',encoding='utf-8').write('\n'.join(out)+'\n')
open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2T/raw/Draft.map','w').write('\n'.join(mp)+'\n')
P
