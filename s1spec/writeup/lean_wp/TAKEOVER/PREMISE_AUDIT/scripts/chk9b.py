import re; src=open('chk8.py').read(); exec(src[:src.index("skipped=[]")])
t=open(B+'LemmaU/QHLink.lean').read(); D={m[1]:L(m[2]) for m in re.finditer(r'  (F[ab]_\d_(?:base|ramp)) := ([0-9.e+-]+)',t)}
for k,l in D.items(): n=int(k[3]); a=.15 if 'base' in k else .11; rec(k,sup(dern([1],2,n) if k[1]=='a' else dern([0,-3],3,n),-a,a),l)
print('TOTAL',len(res),'FAIL',[n for n,v in res.items() if v[2]<0],'min',min((v[2],n) for n,v in res.items()))
