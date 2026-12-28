"""text of premise structures / defs, recursively listed; flags: integral, derivative, sup, function quantifier"""
import re,os,sys
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; D={}
for r,_,fs in os.walk(L):
    for f in fs:
        if f.endswith('.lean'):
            s=open(os.path.join(r,f)).read(); s=re.sub(r'/-.*?-/',' ',s,flags=re.S); s=re.sub(r'--[^\n]*','',s)
            for m in re.finditer(r'^(?:noncomputable |private |protected )?(structure|def|abbrev)\s+([\w\.\'₀-₉]+)(.*?)(?=^\S|\Z)',s,flags=re.S|re.M): D.setdefault(m[2].split('.')[-1],[]).append((os.path.relpath(os.path.join(r,f),L),m[1],m[3]))
names=sys.argv[1:]
def isprop(t): return ': Prop' in t[2][:3000]
seen=set()
def go(n,dep=0):
    if n in seen: return
    seen.add(n)
    for f,k,t in D.get(n,[]):
        if not isprop((f,k,t)): continue
        fl=[]; 
        if '∫' in t: fl.append('INT%d'%t.count('∫'))
        if re.search(r'deriv|Deriv',t): fl.append('DER')
        if re.search(r'sSup|⨆|sInf',t): fl.append('SUP')
        fq=[x for x in re.findall(r'[∀∃]\s*[^,]*?:\s*[^,]*?,',t) if re.search(r'(ℝ|ℕ|Icc[^,]*)\s*→',x)]
        if fq: fl.append('FUN '+' | '.join(' '.join(x.split())[:110] for x in fq[:8]))
        nf=len(re.findall(r'^\s+[\w₀-₉\']+(?: [\w₀-₉\']+)* :',t,flags=re.M)); print('  '*dep+n,f,k,'fields',nf,'len',len(t),fl)
        for w in dict.fromkeys(re.findall(r"[A-Za-z][\w'₀-₉]*",t)):
            if w!=n and w in D and any(isprop(x) for x in D[w]): go(w,dep+1)
for n in names: go(n)
