import re,sys
sys.argv
src=open(sys.argv[1],encoding='utf-8').read()
defs={m.group(1):m.group(2) for m in re.finditer(r"\ndef ([a-z]\d+|E\w+) : PE := (.*)",src)}
def deps(n,seen):
    if n in seen: return
    seen.add(n)
    for d in re.findall(r"\b([a-z]\d+)\b",defs[n]): deps(d,seen)
for top in sys.argv[2:]:
    s=set(); deps(top,s); print(top,len(s))
