"""checker's final block on real near-final data: pilot (stub Arith skipped) must pass len/tn/last; late45 (A too large) must be refused; 3 mutations must be refused"""
import sys,json,shutil,os,time,collections; sys.path.insert(0,'../R_P1X/scripts'); import check_p1data as c
o=c.own_arith_check; c.own_arith_check=lambda N,*a:[] if 'mu' not in N else o(N,*a)
def run(d,n=0): t=time.time(); r=c.check_run(d,n_nodes=n); print(d,'ok',r['ok'],'final',r['final_checked'],dict(collections.Counter(b[0].split('_')[0]+('_'+b[0][4:] if b[0].startswith('len') else '') for b in r['bad'])),r['bad'][:1] and r['bad'][0][0],'%.0fs'%(time.time()-t),flush=True); return r
run('out/pilot'); run('out/late45')
m='out/mut'; 
import contextlib
def mut(name,f):
    shutil.rmtree(m,ignore_errors=True); shutil.copytree('out/pilot',m); f(); print(name,end=' '); run(m)
def e1(): # last slab end sine coefficient n=100 shifted by 1e-12 -> last_4 (1e-4 > 2.9e-6); hash repaired
    import pickle,zlib,hashlib; p=m+'/s_00047.pkl.z'; pr,CI=pickle.loads(zlib.decompress(open(p,'rb').read())); CI[0][99]=int(CI[0][99])+int(2**pr*1e-12); b=zlib.compress(pickle.dumps((pr,CI))); open(p,'wb').write(b); q=m+'/s_00047.json'; j=json.load(open(q)); j['sha256']=hashlib.sha256(b).hexdigest(); json.dump(j,open(q,'w'))
def e2(): q=m+'/s_00047.json'; j=json.load(open(q)); j['h'][0]=str(int(j['h'][0])+1); json.dump(j,open(q,'w'))
mut('mode n=100 +1e-12:',e1); mut('last h +1 unit:',e2); shutil.rmtree(m)
