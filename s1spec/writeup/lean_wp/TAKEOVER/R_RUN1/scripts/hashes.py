import json,hashlib,os,glob,sys
T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/';R=T+'P1X/run1/';L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
s=lambda p:hashlib.sha256(open(p,'rb').read()).hexdigest()
j=json.load(open(R+'init.json'))
for l in open(R+'SCRIPTS_SHA256.txt'):
    h,p=l.split(); b=os.path.basename(p); print('script',b,'now==txt',s(T+p)==h,'init==txt',j['scripts_sha256'].get(b)==h)
o=[b for b,h in j['scripts_sha256'].items() if not os.path.exists(T+'P1X/scripts/'+b) or s(T+'P1X/scripts/'+b)!=h];print('init scripts',len(j['scripts_sha256']),'changed since:',o)
for b,h in j['lean_sha256'].items():
    p=[x for x in glob.glob(L+'**/'+b,recursive=True) if s(x)==h];print('lean',b,'same' if p else 'CHANGED')
print(j['versions'],s(R+'init.json'))
prev=s(R+'init.json');n=0
while os.path.exists(R+f's_{n:05d}.json'):
    k=json.load(open(R+f's_{n:05d}.json'));assert k['prev_sha256']==prev and s(R+f's_{n:05d}.pkl.z')==k['sha256'] and k['i']==n;prev=s(R+f's_{n:05d}.json');
    if n<5 or n>66: print(n,k['done'],k['rss'])
    n+=1
f=json.load(open(R+'final.json'));print('chain slabs',n,'final link',f['prev_sha256']==prev,'final sha',s(R+'final.json'),'last json sha',prev)
rows={}
for l in open(T+'R_RATE/out/run1/rate_results.jsonl'): r=json.loads(l);rows[r['i']]=r
code=hashlib.sha256(open(T+'R_RATE/scripts/check_rate.py','rb').read()+open(T+'R_RATE/scripts/rate_own.py','rb').read()).hexdigest()
print('R_RATE: rows match json sha, code, all sub-pieces:',all(rows[k]['ok'] and rows[k]['json_sha']==s(R+f's_{k:05d}.json') and rows[k]['code']==code and rows[k]['passed']==rows[k]['Q'] for k in range(n)),sum(rows[k]['Q'] for k in range(n)),'worst pivot',min(rows[k]['worst'] for k in range(n)))
