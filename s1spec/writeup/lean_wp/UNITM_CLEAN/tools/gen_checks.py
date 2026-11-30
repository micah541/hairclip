#!/usr/bin/env python3
"""Generate a Lean scratch file printing the statements of all (non-private) declarations of given Hairclip files.
theorem/lemma/instance -> #check @X ; def/abbrev/structure -> #print X ; each also under pp.all.
usage: gen_checks.py out.lean out_names.txt import1,import2,... file1.lean [file2.lean ...]
       a file argument 'F.lean:NS' restricts to declarations inside namespace suffix NS (e.g. FFc)."""
import re,sys
R='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
def decls(path,only=None):
    ns=[]; out=[]
    for ln in open(path,encoding='utf-8'):
        m=re.match(r"\s*namespace\s+([A-Za-z_][\w.']*)\s*$",ln)
        if m: ns.append(m.group(1)); continue
        m=re.match(r'\s*end\s+(\S+)\s*$',ln)
        if m and ns and ns[-1]==m.group(1): ns.pop(); continue
        m=re.match(r'(private\s+)?(?:protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|structure|abbrev|instance)\s+([^\s:({\[]+)',ln)
        if m:
            if m.group(1): out.append(('private',m.group(2),'.'.join(ns+[m.group(3)]))); continue
            full='.'.join(ns+[m.group(3)])
            if only is not None and not (len(ns)>0 and ns[-1]==only): continue
            if only is None and 'FFc' in ns: continue
            out.append(('pub',m.group(2),full))
    return out
o,names,imps=sys.argv[1],sys.argv[2],sys.argv[3].split(',')
L=['import '+i for i in imps]+['']
N=[]
for a in sys.argv[4:]:
    f,_,only=a.partition(':')
    for vis,kind,full in decls(R+f,only or None):
        if vis=='private': N.append(f+'\tPRIVATE\t'+full); continue
        N.append(f+'\t'+kind+'\t'+full)
        c=('#check @' if kind in ('theorem','lemma','instance') else '#print ')+full
        L+=['#check "@@MARK '+full+'"',c,'#check "@@MARK-PPALL '+full+'"','set_option pp.all true in',c]
open(o,'w',encoding='utf-8').write('\n'.join(L)+'\n'); open(names,'w').write('\n'.join(N)+'\n')
print(len(N),'decls')
