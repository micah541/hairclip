"""run dir for the REAL drive.py: pilot slabs 0..n-1 as stored, A,Y of the last one set by hand; driver then resumes at slab n (tests resume, rates, find, final block)."""
import sys,os,json,shutil
P,R,n,A,Y,Aend=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),sys.argv[6]
os.makedirs(R); c=json.load(open(P+'/config.json')); c.update(Aend=Aend,scale='1.06',kstar='52'); json.dump(c,open(R+'/config.json','w'),indent=1)
shutil.copy(P+'/init.json',R)
for i in range(n):
    for e in ('.json','.pkl.z'): shutil.copy(f'{P}/s_{i:05d}{e}',R)
p=f'{R}/s_{n-1:05d}.json'; j=json.load(open(p)); j['A']=A; j['Y']=Y; j['next']['K']=48; json.dump(j,open(p,'w'))
