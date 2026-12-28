import json,glob,os; T='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
A,B=T+'S1FINE/out4/',T+'R_S1FINE/tmp/re/o/'; a={os.path.basename(f) for f in glob.glob(A+'*.json')}; b={os.path.basename(f) for f in glob.glob(B+'*.json')}
print('missing in rerun',sorted(a-b)); n=d=0; st={}; mx=0
rows=lambda f:json.load(open(f))['rows']
for f in sorted(a&b):
    x,y=rows(A+f),rows(B+f)
    if len(x)!=len(y): print('row count',f,len(x),len(y))
    for r,s in zip(x,y):
        n+=1; st[s['status']]=st.get(s['status'],0)+1
        if (r['field'],r['status'],r['own_lo'],r['own_hi'],r.get('lean'))!=(s['field'],s['status'],s['own_lo'],s['own_hi'],s.get('lean')): d+=1; d<6 and print(f,r['field'],r['status'],s['status'],r['own_hi'],s['own_hi'])
print('rows',n,'different',d,st)
