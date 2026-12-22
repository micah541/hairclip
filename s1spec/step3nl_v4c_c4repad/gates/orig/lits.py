import re, glob, hashlib
from fractions import Fraction as F
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
def allLits(path):
    s=open(path).read(); out={}
    for n,v in re.findall(r'\n\s*([A-Za-z_][A-Za-z0-9_]*)\s*:=\s*\(?(-?[0-9][0-9.]*(?:[eE][-+]?[0-9]+)?)\)?\s*(?:--.*)?(?=\n)', s):
        out[n]=F(v)
    return out, hashlib.sha256(open(path,'rb').read()).hexdigest()
def load():
    M,hM=allLits(L+'ModM/Const.lean')
    E,hE=allLits(L+'E02S/Const.lean')
    ce=[p for p in glob.glob(L+'EIS/*.lean') if 'BETA0_dlead :=' in open(p).read()][0]
    I,hI=allLits(ce)
    return M,E,I,{'ModM/Const.lean':hM,'E02S/Const.lean':hE,ce.replace(L,''):hI}
