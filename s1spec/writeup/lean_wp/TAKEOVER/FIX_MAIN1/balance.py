import re,sys
s=open(sys.argv[1],encoding='utf-8').read()
# strip comments
lines=[re.sub(r'(?<!\\)%.*','',l) for l in s.split('\n')]
t='\n'.join(lines)
# braces (ignore escaped)
depth=0; minpos=None
for i,ch in enumerate(t):
    if ch=='{' and t[i-1]!='\\': depth+=1
    elif ch=='}' and t[i-1]!='\\':
        depth-=1
        if depth<0 and minpos is None: minpos=i
print('brace final depth',depth,'first negative at',minpos)
st=[]; bad=[]
for m in re.finditer(r'\\(begin|end)\{([^}]*)\}',t):
    if m.group(1)=='begin': st.append((m.group(2),t.count('\n',0,m.start())+1))
    else:
        if not st or st[-1][0]!=m.group(2): bad.append((m.group(2),t.count('\n',0,m.start())+1,st[-1] if st else None))
        else: st.pop()
print('env unclosed',st,'mismatches',bad[:5])
# display math balance
print('\\[ count',t.count('\\['),'\\] count',t.count('\\]'))
print('$ count parity', (len(re.findall(r'(?<!\\)\$',t)))%2)
labels=set(re.findall(r'\\label\{([^}]*)\}',t)); refs=set(re.findall(r'\\(?:ref|eqref)\{([^}]*)\}',t))
print('undefined refs',sorted(refs-labels))
cites=set(c for g in re.findall(r'\\cite\{([^}]*)\}',t) for c in g.split(','))
bibs=set(re.findall(r'\\bibitem\{([^}]*)\}',t)); print('undefined cites',sorted(cites-bibs))
