# show.py : Draft.log with line numbers mapped back to the source files
import re,sys
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2T/raw/'
mp=[l.split() for l in open(T+'Draft.map')]; mp=[(a,int(b),int(c)) for a,b,c in mp]
n=int(sys.argv[1]) if len(sys.argv)>1 else 700
def f(m):
    k=int(m.group(1)); r=[x for x in mp if x[1]<=k][-1]
    return f"{r[0]}:{k-r[1]+r[2]}:"
for l in open(T+'Draft.log',encoding='utf-8'):
    print(re.sub(r'CWFlow/Hairclip/P2T/Draft\.lean:(\d+):',f,l.rstrip())[:n])
