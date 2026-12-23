"""recursive closure of Cert1L/2L/3L: print comment-stripped text of every structure/Prop def reached"""
import re,os,sys
ROOT='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
def strip(s):
    o=[];d=0;i=0
    while i<len(s):
        if s.startswith('/-',i): d+=1;i+=2
        elif s.startswith('-/',i) and d: d-=1;i+=2
        elif d: i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i); i=j if j>=0 else len(s)
        else: o.append(s[i]);i+=1
    return ''.join(o)
D={}
H=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|irreducible)\s+)*(structure|def|abbrev|theorem|lemma|instance|example|end|namespace|section|variable|open|#guard\w*|#print|set_option|import|omit|include|attribute|inductive)\b')
for dp,_,fs in os.walk(ROOT):
    for f in fs:
        if not f.endswith('.lean'): continue
        L=strip(open(dp+'/'+f,encoding='utf-8').read()).split('\n'); cur=None
        for l in L:
            m=H.match(l)
            if m:
                cur=None
                if m[1] in('structure','def','abbrev'):
                    n=l[m.end():].split()[0]; cur=(os.path.relpath(dp+'/'+f,ROOT),n); D.setdefault(n,{}).setdefault(cur[0],[]); D[n][cur[0]].append(m[1])
            if cur and l.strip(): D[cur[1]][cur[0]].append(l)
if __name__=='__main__':
    for n in sys.argv[1:]:
        for f,t in D.get(n,{'NOT FOUND':[]}).items(): print('=====',n,f); print('\n'.join(t[1:]))
