import re,glob,os,hashlib,sys
H='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
pk={'WP21a':glob.glob(H+'/EI/L0*.lean'),'WP21b':glob.glob(H+'/EI/Mod*.lean'),'WP21d':glob.glob(H+'/EI/Sups*.lean'),
'WP15b':glob.glob(H+'/Lift/*.lean')+[H+'/K5JoinOpen.lean',H+'/K5JoinV2.lean',H+'/K5JoinV2Statement.lean']}
res={}
for p,fs in pk.items():
    logs=glob.glob(p+'/logs/raw_*.log')
    for f in sorted(fs):
        b=os.path.basename(f)[:-5]; sha=hashlib.sha256(open(f,'rb').read()).hexdigest()
        best=None
        for l in logs:
            t=open(l,errors='replace').read()
            if not re.search(r'raw_(Lift_)?'+b+r'_',os.path.basename(l)): continue
            m=re.findall(r'^== (\S+T\S+)',t,re.M)
            s=re.findall(r'sha256_start (\w+)',t); e=re.findall(r'sha256_end (\w+)',t)
            rc=re.findall(r'rc=(\S+)',t)
            ts=m[0] if m else '?'
            if best is None or ts>best[0]: best=(ts,os.path.basename(l),s,e,rc,t)
        if not best: print(p,b,'NO LOG'); continue
        ts,l,s,e,rc,t=best
        ok = s and e and s[-1]==sha and e[-1]==sha and rc and rc[-1]=='0'
        errs=len(re.findall(r'error|warning|sorry',t.split('token scan')[-1] if 'token scan' in t else t))
        imps=re.findall(r'^import CWFlow\.Hairclip\.(\S+)',open(f).read(),re.M)
        res[b]=(ts,imps)
        print(p,b,ts,l,'rc',rc,'sha_ok',bool(ok),'err/warn-words',errs, 'heavy' ,re.findall(r'heavy=\S+',t))
# order check
for b,(ts,imps) in res.items():
    for i in imps:
        ib=i.split('.')[-1]
        if ib in res and res[ib][0]>ts: print('ORDER PROBLEM',b,ts,'imports',ib,res[ib][0])
