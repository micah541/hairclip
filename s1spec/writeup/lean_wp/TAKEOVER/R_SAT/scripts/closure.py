"""all definitions reachable from given names, printed in full text (comments stripped), once each; usage closure.py NAME... [--list]"""
import re,os,sys
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/'; D={}
for r,_,fs in os.walk(L):
    for f in fs:
        if f.endswith('.lean'):
            s=open(os.path.join(r,f)).read(); s=re.sub(r'/-.*?-/',' ',s,flags=re.S); s=re.sub(r'--[^\n]*','',s); ns=''
            for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )?(structure|def|abbrev|inductive)\s+([\w\.\'₀-₉]+)(.*?)(?=^\S|\Z)',s,flags=re.S|re.M):
                pre=s[:m.start()]; st=[]
                for q in re.finditer(r'^(namespace|end)\s+([\w\.]+)\s*$',pre,re.M):
                    if q[1]=='namespace': st.append(q[2])
                    elif st and st[-1]==q[2]: st.pop()
                D.setdefault(m[2].split('.')[-1],[]).append((os.path.relpath(os.path.join(r,f),L),m[1],'.'.join(st+[m[2]]),m[3]))
if __name__=='__main__':
    a=sys.argv[1:]; lst='--list' in a; a=[x for x in a if x!='--list']; seen=set(); 
    def go(n,d):
        if n in seen: return
        seen.add(n)
        for f,k,full,t in D.get(n,[]):
            if 'Redux2' in f: continue
            print('%s[%s] %s %s (%d)'%('  '*d if lst else '',f,k,full,len(t)) + ('' if lst else '\n'+k+' '+full+t.rstrip()+'\n'))
        for f,k,full,t in D.get(n,[]):
            for w in dict.fromkeys(re.findall(r"[A-Za-zα-ωΑ-Ω][\w'₀-₉]*",t)):
                if w in D and len(w)>1: go(w,d+1)
    for n in a: go(n,0)
