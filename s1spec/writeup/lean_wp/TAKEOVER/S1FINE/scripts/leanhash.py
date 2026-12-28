"""record log/lean/SOURCES_SHA256.txt: hash of each S1Fine source, its last change, the end of its compile (.done), rc; asserts source unchanged since the compile, compile order, equality with out/lean_sha.txt"""
import hashlib,os,re,time; D=os.path.dirname(os.path.abspath(__file__))+'/..'; R='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/S1Fine/'; old=open(D+'/out/lean_sha.txt').read(); out=[]; last={}
F=sorted(f[:-5] for f in os.listdir(R) if f.endswith('.lean'))
for n in F:
    b=open(R+n+'.lean','rb').read(); h=hashlib.sha256(b).hexdigest(); L=D+'/log/lean/%s.log'%n; t=open(L,errors='replace').read(); ms=os.path.getmtime(R+n+'.lean'); done=os.path.getmtime(D+'/log/lean/%s.done'%n); w=float(re.findall(r'wall ([\d.]+) s',t)[-1]); last[n]=(done-w,done,b.decode())
    assert re.search(r'S1Fine/%s\.lean: rc=0 '%n,t) and h in old and ms<done-w,(n,ms,done,w)
    f=lambda x:time.strftime('%Y-%m-%d %H:%M:%S',time.localtime(x)); out.append('%s  S1Fine/%s.lean  changed %s  compiled %s .. %s rc=0  log %s'%(h,n,f(ms),f(done-w),f(done),hashlib.sha256(open(L,'rb').read()).hexdigest()[:16]))
for n in F:
    for d in re.findall(r'import CWFlow\.Hairclip\.S1Fine\.(\w+)',last[n][2]): assert last[d][1]<=last[n][0]+1,(n,'older than',d)
open(D+'/log/lean/SOURCES_SHA256.txt','w').write('\n'.join(out)+'\nall sources unchanged since their compile started; imports compiled before their users; hashes = out/lean_sha.txt\n'); print('\n'.join(out),'\nok')
