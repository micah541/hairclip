# concatenate the P1X files (after Jets) into P1X/Scratch.lean, keeping a line map
import re
D='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P1X/'; F=['Level0','Level5','Step','Time','Chain','Sol','Main']
out=['import CWFlow.Hairclip.P1X.Jets','import CWFlow.Hairclip.P2.Close','import CWFlow.Hairclip.Cert4Split.Statements','']; mp=[]
for f in F:
    ls=open(D+f+'.lean').read().split('\n'); ns=False; mp.append((len(out)+1,f)); out.append('section Part'+f)
    for l in ls:
        if l.startswith('import ') or l.startswith('noncomputable section'): out.append('-- '+l if not l.startswith('non') else 'noncomputable section'); 
        else: out.append(l)
    out.append('end' if True else ''); out.append('end Part'+f)
open(D+'Scratch.lean','w').write('\n'.join(out)+'\n'); print(mp)
