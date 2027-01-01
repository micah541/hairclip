import sys,re
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/S1FINE/scripts')
def strip(s):
    o='';i=0;d=0
    while i<len(s):
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d: i+=1;continue
        if s.startswith('--',i): i=s.index('\n',i);continue
        o+=s[i];i+=1
    return o
def rows(f,st):
    s=strip(open(f,encoding='utf-8').read()); b=re.split(r'structure '+st+r'\b',s,maxsplit=1)[1].split('where',1)[1]; b=re.split(r'\n(?=\S)',b)[0]
    return [(a,' '.join(c.split())) for a,c in re.findall(r'^  (\w+) :\s*(.*?)(?=^  \w+ :|\Z)',b,re.S|re.M)]
if __name__=='__main__':
    for a,c in rows(sys.argv[1],sys.argv[2]): print(a,':',c[:int(sys.argv[3])])
