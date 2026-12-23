# negative tests: the checker must reject these mutations
import json,subprocess,copy
c=json.load(open('../out/cert.json')); 
def t(nm,f):
    d=copy.deepcopy(c); f(d); json.dump(d,open('../out/neg.json','w')); r=subprocess.run(['python3','-I','check.py','../out/neg.json'],capture_output=True); print(nm,'rejected' if r.returncode else 'ACCEPTED (bad)')
def a(d): d['Pm'][60][0][3]+=2**70
def b(d): d['Pp']=d['Pm']; 
def e(d): d['Wm'][50][2][0]-=d['Wm'][50][2][0]//50
def g(d): d['zeta'][1]=str(int(d['zeta'][1])*3)
def h(d): d['em'],d['ep']=d['ep'],d['em']
for nm,f in (('coefficient',a),('P+ replaced by P-',b),('error bound 2% lower',e),('zeta/3',g),('eps swapped',h)): t(nm,f)
