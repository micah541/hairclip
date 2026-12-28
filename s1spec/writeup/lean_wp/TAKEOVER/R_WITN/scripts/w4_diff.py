"""Own field-by-field comparison of the F/N structures with the originals after the substitution hh/U -> explicit formulas."""
import re
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; rd=lambda f:open(L+f,encoding='utf-8').read(); N=rd('P2W/CertN.lean')
def fields(t,name):
    m=re.search(r'^structure '+name+r'\b.*?(?=^\S|\Z)(?:(?=\Z)|)',t,re.M|re.S); i=t.index('structure '+name+' '); body=re.split(r'\n(?=\S)',t[i:],maxsplit=1)[0]; body=body[body.index(' where\n')+7:]
    body=re.sub(r'/--.*?-/','',body,flags=re.S); out={}; cur=None
    for ln in body.split('\n'):
        m=re.match(r'^  ([^\s:()]+) : (.*)$',ln)
        if m: cur=m[1]; out[cur]=m[2]
        elif cur: out[cur]+=' '+ln.strip()
    return {k:re.sub(r'\s+',' ',v).strip() for k,v in out.items()}
norm=lambda s:re.sub(r'\bP2T?\.|\bP2A\.|\bP2\.','',s)
P=[('Zone0F','Zone0','P2/Zone0.lean'),('Cert0F','Cert0N','P2A/BaseCert.lean'),('Cert4F','Cert4','P2/BootAt.lean'),('FrameNumF','FrameNum','P2T/Frame.lean'),('TipCertF','TipCert','P2T/Cert.lean'),('RayCertF','RayCert','P2T/Cert.lean'),('NormNumF','NormNum','P2T/Link.lean'),('SlabCertF','SlabCertN','P2A/BaseCert.lean'),('CertForN','CertFor','P2A/BaseCert.lean')]
import glob
for a,b,f in P:
    if a=='Zone0F': f=next(p for p in glob.glob(L+'P2/*.lean') if 'structure Zone0 ' in open(p,encoding='utf-8').read())[len(L):]
    A,B=fields(N,a),fields(rd(f),b); 
    print('==',a,'vs',f,b,'dropped',[k for k in B if k not in A],'new',[k for k in A if k not in B])
    for k in A:
        if k in B and norm(A[k])!=norm(B[k]):
            x=norm(A[k]).replace('UE J rW th l','U').replace('UE J r th l','U').replace('(ksE J.W th l)','ks')
            print('   ',k,'SAME after UE->U, ksE->ks' if x==norm(B[k]) else 'DIFF\n      N: '+A[k]+'\n      O: '+B[k])
