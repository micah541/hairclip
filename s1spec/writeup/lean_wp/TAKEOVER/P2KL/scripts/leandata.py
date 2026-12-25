"""reads the integer data from the Lean files P2K/T00..T11.lean, P2K/Pieces.lean"""
import re,ast,hashlib
D='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2K/'; SHA={}
def rd(n): b=open(D+n,'rb').read(); SHA[n]=hashlib.sha256(b).hexdigest(); return b.decode()
def lst(s,n): return ast.literal_eval(re.search(r'def %s : [^=]*:= (\[.*?\])\n\n'%n,s,re.S).group(1))
def tables():
  d=rd('Defs.lean'); names=re.search(r'def tabs : List RawT := \[(.*?)\]',d).group(1).split(', '); o=[]
  for n in names:
    s=rd(n+'.lean'); y,c=re.search(r'def %s : RawT := ⟨(.*?), (.*?)⟩'%n,s).groups(); f=lambda e:sum((lst(s,q) for q in e.split(' ++ ')),[]); o.append(dict(Y=f(y),C=f(c)))
    assert len(o[-1]['Y'])==71 and all(len(r)==10 for r in o[-1]['Y']) and len(o[-1]['C'])==70 and all(len(r)==10 and all(len(u)==5 for u in r) for r in o[-1]['C'])
  return o
def pieces():
  s=rd('Pieces.lean'); f=re.search(r'structure Piece where\n(.*?)\n\n',s,re.S).group(1).split('\n'); assert [q.split(':')[0].strip() for q in f]==['sl','a','b','n','t','be']
  o=[]
  for n in re.search(r'def pieces : List Piece := (.*)\n',s).group(1).split(' ++ '): o+=ast.literal_eval(re.search(r'def %s : List Piece := (\[.*?\])\n\n'%n,s,re.S).group(1).replace('⟨','(').replace('⟩',')'))
  return o
