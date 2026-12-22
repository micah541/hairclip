"""comment-stripped comparison of tracked Lean files, working tree vs git HEAD (nested /- -/, --, strings respected); whitespace collapsed"""
import subprocess as sp
R='/mnt/c/Users/micahw/hairclip/'
def g(*a): return sp.run(['git','-C',R,*a],capture_output=True,check=True).stdout
def strip(t):
    t=t.replace('\r',''); o=[]; i=0; d=0; n=len(t)
    while i<n:
        c=t[i:i+2]
        if d:
            if c=='/-': d+=1; i+=2
            elif c=='-/': d-=1; i+=2
            else: i+=1
        elif c=='/-': d=1; i+=2; o.append(' ')
        elif c=='--':
            while i<n and t[i]!='\n': i+=1
        elif t[i]=='"':
            j=i+1
            while t[j]!='"': j+=2 if t[j]=='\\' else 1
            o.append(t[i:j+1]); i=j+1
        else: o.append(t[i]); i+=1
    assert d==0; return ' '.join(''.join(o).split())
print('HEAD',g('rev-parse','HEAD').decode().strip())
for f in g('diff','--name-only','HEAD','--','lean').decode().split():
    a=g('show','HEAD:'+f).decode(); 
    try: b=open(R+f,encoding='utf8',newline='').read()
    except FileNotFoundError: print('DELETED',f); continue
    print('CODE CHANGED' if strip(a)!=strip(b) else 'comments only',f)
print('untracked:'); print(g('ls-files','-o','--exclude-standard','--','lean').decode())
import re
N=re.compile(r'(?<![A-Za-z_\d.])\d+(\.\d+)?([eE][-+]?\d+)?')
for f in ('E02S/Const','ModM/Const','ModM/Arith'):
    p='lean/CWFlow/Hairclip/%s.lean'%f; a=strip(g('show','HEAD:'+p).decode()); b=strip(open(R+p,encoding='utf8').read()); A=a.split(' '); B=b.split(' ')
    print(f,'same after masking numerals:',N.sub('#',a)==N.sub('#',b),'numerals changed:',sum(x!=y for x,y in zip(A,B)) if len(A)==len(B) else 'token count differs')
