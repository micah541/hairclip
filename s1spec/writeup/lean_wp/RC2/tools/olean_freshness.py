import re,os,glob,time
R='/mnt/c/Users/micahw/agents/lean/CWFlow'
def src(m): return R+'/'+m.replace('.','/')+'.lean'
def ol(m): return R+'/.lake/build/lib/lean/'+m.replace('.','/')+'.olean'
imp={}
def imports(m):
    if m in imp: return imp[m]
    try: t=open(src(m),encoding='utf8').read()
    except Exception as e: imp[m]=None; return None
    imp[m]=[x for x in re.findall(r'^import\s+(\S+)',t,re.M) if x.startswith('CWFlow') or x.startswith('HairclipGlue')]
    return imp[m]
roots=[]
for g in ['EI/L0*','EI/Mod*','EI/Sups*','Lift/*','K5JoinOpen','K5JoinV2','K5JoinV2Statement']:
    for f in glob.glob(R+'/CWFlow/Hairclip/'+g+('.lean' if not g.endswith('*') else '.lean')):
        roots.append(os.path.relpath(f,R)[:-5].replace('/','.'))
seen=set(); st=list(roots)
while st:
    m=st.pop()
    if m in seen: continue
    seen.add(m); i=imports(m)
    if i: st+=i
f=lambda t: time.strftime('%m-%d %H:%M:%S',time.localtime(t))
bad=0
for m in sorted(seen):
    if imp[m] is None: print('NOSRC',m); continue
    if not os.path.exists(ol(m)): print('NO OLEAN',m); bad+=1; continue
    so,oo=os.path.getmtime(src(m)),os.path.getmtime(ol(m))
    if so>oo: print('SRC NEWER',m,f(so),f(oo)); bad+=1
    for d in imp[m]:
        if os.path.exists(ol(d)) and os.path.getmtime(ol(d))>oo: print('DEP OLEAN NEWER',m,f(oo),'<-',d,f(os.path.getmtime(ol(d)))); bad+=1
print(len(seen),'modules in closure; flags',bad)
