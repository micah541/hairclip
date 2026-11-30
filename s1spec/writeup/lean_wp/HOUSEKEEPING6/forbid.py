import re,sys
R='/mnt/c/Users/micahw/agents/lean/CWFlow/'
toks=['sorry','axiom','native_decide','implemented_by','maxHeartbeats']
def strip(s):
    # remove block comments (nested) and line comments, and string literals
    out=[];i=0;d=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d: out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i); j=n if j<0 else j; i=j;continue
        if s[i]=='"':
            j=i+1
            while j<n and s[j]!='"': j+= 2 if s[j]=='\\' else 1
            out.append('""');i=j+1;continue
        out.append(s[i]);i+=1
    return ''.join(out)
code=0;word=0
for f in open('commit_filelist.txt').read().split():
    s=open(R+f,encoding='utf-8').read()
    for t in toks:
        for m in re.finditer(r'\b'+t+r'\b',s): word+=1; print('WORD',f,t,s.count('\n',0,m.start())+1)
    c=strip(s)
    for t in toks:
        for m in re.finditer(r'\b'+t+r'\b',c): code+=1; print('CODE',f,t,c.count('\n',0,m.start())+1)
print('word hits',word,'code hits',code)
