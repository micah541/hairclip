# Scan #guard_msgs blocks: classify expected messages for #print axioms guards.
import os,re,sys,collections
root=sys.argv[1]; dirs=['CWFlow/Hairclip','CWFlow/HairclipGlue','CWFlow/Curve']
cnt=collections.Counter(); bad=[]; files=set(); tot=0
std=re.compile(r"depends on axioms: \[propext, Classical\.choice, Quot\.sound\]")
for d in dirs:
  for dp,_,fn in os.walk(os.path.join(root,d)):
    for f in fn:
      if not f.endswith('.lean'): continue
      p=os.path.join(dp,f); s=open(p,encoding='utf-8').read()
      for m in re.finditer(r'(/--((?:(?!-/).)*?)-/\s*)?#guard_msgs(?:\s+\([^)]*\))?\s+in\s+#print\s+axioms\s+(\S+)',s,re.S):
        tot+=1; files.add(p); doc=m.group(2) or ''
        if std.search(doc): cnt['std']+=1
        elif 'does not depend on any axioms' in doc: cnt['none']+=1
        else: cnt['other']+=1; bad.append((os.path.relpath(p,root),m.group(3),doc.strip()[:200]))
      for m in re.finditer(r'#guard_msgs',s): cnt['all_guard_msgs']+=1
      for m in re.finditer(r'#print\s+axioms',s): cnt['all_print_axioms']+=1
print('axiom guards',tot,'in',len(files),'files',dict(cnt))
for b in bad: print('NONSTD',b)
