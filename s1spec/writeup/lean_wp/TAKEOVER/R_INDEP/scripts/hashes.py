"""Delta check (3): recompute all hashes of INDEP_CHECK; f3 rows against round 1."""
import json,hashlib,os,glob
B='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/INDEP_CHECK/'; H=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest()
P=json.load(open(B+'PIN_LIST.json')); n=bad=0
def walk(d,pre=''):
    global n,bad
    for k,v in d.items():
        if isinstance(v,dict): walk(v,pre+k+'/')
        elif isinstance(v,str) and len(v)==64:
            f=k if k.startswith('/') else B+k
            if not os.path.exists(f):
                c=[r+k for r in ('/home/claude/','/home/claude/s1spec/','/mnt/c/Users/micahw/hairclip/','/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/','/home/claude/s1spec/indep_check_scratch/') if os.path.exists(r+k)]; f=c[0] if c else None
            n+=1
            if f is None or H(f)!=v: bad+=1; print('MISMATCH/absent',pre+k)
walk(P); print('pins',n,'bad',bad,'keys',list(P))
S=[os.path.basename(f) for f in glob.glob(B+'scripts/*')]; print('scripts not pinned',[s for s in S if 'scripts/'+s not in json.dumps(P)])
codes=set(); 
for f in sorted(glob.glob(B+'out/*.json')):
    b=os.path.basename(f); d=json.load(open(f)); v=d.get('versions')
    if not v: print('no versions',b); continue
    codes.add(v['code_all']); assert hashlib.sha256(json.dumps(v['code'],sort_keys=True).encode()).hexdigest()==v['code_all']
    for x,h in v['code'].items():
        if H(B+'scripts/'+x)!=h: print('script changed',b,x)
    for x,h in v['data'].items():
        if H('/home/claude/s1spec/indep_check_scratch/'+x)!=h: print('data changed',b,x)
    for x,h in v.get('lean',{}).items():
        if H('/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'+x)!=h: print('lean changed',b,x)
    if v['code'].keys()!=set(v['code']): pass
print('code versions',codes)
for b in ('f3_mod','f3_ff','theta','nl0_lin','nl0_gam','nl0_rem','nl0_sl','nl0_strip3','nl0_strip4','nl0_strip5','e02_gard','eiw'):
    try: o={r['field']:(r['own_lo'],r['own_hi']) for r in json.load(open(B+'out_round1/%s.json'%b))['rows']}
    except FileNotFoundError: print(b,'no round-1 file'); continue
    q={r['field']:(r['own_lo'],r['own_hi']) for r in json.load(open(B+'out/%s.json'%b))['rows']}; c=[k for k in q if k in o]; print(b,'rows',len(q),'common',len(c),'changed value',sum(q[k]!=o[k] for k in c),'env',json.load(open(B+'out/%s.json'%b))['env'])
a={r['field']:r['status'] for r in json.load(open(B+'out_round1/SUMMARY.json'))['rows']}; z={r['field']:r['status'] for r in json.load(open(B+'out/SUMMARY.json'))['rows']}
print('round1 rows',len(a),'now',len(z),'missing',[k for k in a if k not in z],'new',[k for k in z if k not in a],'status changed',[(k,a[k],z[k]) for k in a if k in z and a[k]!=z[k]])
