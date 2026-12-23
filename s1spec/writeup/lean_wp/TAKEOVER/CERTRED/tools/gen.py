import re,sys
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
def lines(p): return open(L+p,encoding='utf8').read().split('\n')

def extract(p, start_pat, end_idx_pat):
    ls=lines(p)
    s=next(i for i,l in enumerate(ls) if l.startswith(start_pat))
    # include preceding doc comment? we take structure header only; doc handled separately
    e=next(i for i in range(s+1,len(ls)) if re.match(end_idx_pat,ls[i]))
    return ls[s:e]

def blocks(body):
    """split structure body (after header line) into field blocks"""
    out=[];cur=[];indoc=False
    for l in body:
        starts_doc = l.startswith('  /--')
        starts_field = re.match(r'  [A-Za-z0-9_\']+ :',l) is not None
        if not indoc and (starts_doc or starts_field):
            if starts_field and cur and not cur_has_field(cur):
                cur.append(l)   # field following its doc
            else:
                if cur: out.append(cur)
                cur=[l]
        else:
            cur.append(l)
        if starts_doc and '-/' not in l: indoc=True
        elif indoc and '-/' in l: indoc=False
        if starts_doc and '-/' in l[5:]: indoc=False
    if cur: out.append(cur)
    return out
def cur_has_field(b):
    return any(re.match(r'  [A-Za-z0-9_\']+ :',l) for l in b)
def fname(b):
    for l in b:
        m=re.match(r'  ([A-Za-z0-9_\']+) :',l)
        if m: return m.group(1)
def reduce(p,start_pat,end_pat,drop,newname,oldname,hdr_extra=None):
    ls=extract(p,start_pat,end_pat)
    hdr=ls[0]
    assert oldname in hdr
    hdr=hdr.replace(oldname,newname,1)
    bl=blocks(ls[1:])
    # strip trailing blank lines of last block
    names=[fname(b) for b in bl]
    for d in drop: assert d in names,(d,names)
    kept=[b for b in bl if fname(b) not in drop]
    txt=[hdr]
    for b in kept: txt+=b
    while txt and txt[-1].strip()=='' : txt.pop()
    return '\n'.join(txt), names, [n for n in names if n not in drop]

drop_mod=sys.argv[1].split(',') if len(sys.argv)>1 and sys.argv[1] else []
mod,mn,mk=reduce('ModM/Statement.lean','structure NumMod (C','^/-- The box of the non-linear',
  ['EA0','EA1','EA2','EB0','EB1','EB2','SU0','SU1','SU2']+drop_mod,'NumModR','NumMod')
ff,fn,fk=reduce('ModM/FFields.lean','structure NumModFF ','^/-! ### The generic row',['f3c1'],'NumModFFR','NumModFF')
sp,sn,sk=reduce('E02S/Spectral.lean','structure NumSpectral ','^end CWFlow',['lamt'],'NumSpectralR','NumSpectral')
ql,qn,qk=reduce('LemmaU/PUQLinkL.lean','structure QLinkL ','^/-- `QLinkL QHair',['int_W_integrable'],'QLinkLR','QLinkL')
print(mn,file=sys.stderr);print(mk,file=sys.stderr)
print(len(fn),len(fk),len(sn),len(sk),len(qn),len(qk),file=sys.stderr)
H=open('/tmp/claude-1000/s/232534144914/scratchpad/cr/Structs_head.txt').read()
out=H
out+="\nnamespace CWFlow.Hairclip.E02S\n\nopen CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS\n\n"
out+="/-- `NumSpectral` without the field `lamt` (`D.lamt = -C.LAMTabs`, a definitional fact for `slowData6F`). -/\n"+sp+"\n\nend CWFlow.Hairclip.E02S\n"
out+="\nnamespace CWFlow.Hairclip.ModM\n\nopen CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6\n\nvariable (S : Shrinker) (D : SlowData)\n\n"
out+="/-- `NumMod` without `EA0-2, EB0-2, SU0-2"+(", "+", ".join(drop_mod) if drop_mod else "")+"` (proved from `NumModFF`, `ModM/FFDerive.lean`). -/\n"+mod+"\n\n"
out+="/-- `NumModFF` without the field `f3c1` (`ContDiffOn ℝ 1 D.f3 …`, which follows from `IsF3Def`). -/\n"+ff+"\n\nend CWFlow.Hairclip.ModM\n"
out+="\nnamespace CWFlow.Hairclip.Step3.LemmaU.PU\n\nopen CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair CWFlow.Hairclip.QLeaf\n\n"
out+="/-- `QLinkL` without the field `int_W_integrable` (`CertRed.int_W_integrable_holds`). -/\n"+ql+"\n\n"
out+="/-- `NumUCanonOL` with `QLinkLR`. -/\ndef NumUCanonOLR : Prop := (NumUHair QHair ∧ QLinkLR QHair) ∧ QLinkOuter QoHair\n\nend CWFlow.Hairclip.Step3.LemmaU.PU\n"
open('/tmp/claude-1000/s/232534144914/scratchpad/cr/Structs_body.txt','w').write(out)
import json
json.dump({'mod_drop':mn,'mod_keep':mk,'ff_keep':fk,'sp_keep':sk,'ql_keep':qk},open('/tmp/claude-1000/s/232534144914/scratchpad/cr/names.json','w'))
