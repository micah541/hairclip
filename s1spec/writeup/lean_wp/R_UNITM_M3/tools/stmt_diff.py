#!/usr/bin/env python3
"""RM5: textual identity of the M3 statements with their originals after the declared substitutions."""
import re,sys,json
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
SN='/home/claude/s1spec/writeup/lean_wp/UNITM_M3/snap/'
def body(path,name):
    s=open(path,encoding='utf-8').read()
    m=re.search(r'\ndef '+re.escape(name)+r' : Prop :=\n(.*?)\n\n',s,re.S)
    assert m,name
    return ' '.join(m.group(1).split())
res={}
for new,old in (('modBounds2_statement','modBounds_statement'),('modBoundsR2_2_statement','modBoundsR2_statement'),('modFine2_statement','modFine_statement')):
    a=body(SN+'Exports2.lean',new); b=body(L+'ModM/Statement.lean',old)
    a2=a.replace('(B Bf : Finset ℝ)','(B : Finset ℝ)').replace('ModHyp2 S D modC eiC e02C B Bf','ModHyp S D modC eiC e02C B')
    res[new]=(a2==b)
a=body(SN+'E02Block.lean','E02_hair_block_statement'); b=body(L+'E02S/Statement.lean','E02_hair_statement')
a2=a.replace('(B Bf : Finset ℝ)','(B : Finset ℝ)').replace(' → ModHairNum S D B Bf →',' →')
res['E02_hair_block_statement']=(a2==b)
json.dump(res,open(sys.argv[1],'w'),indent=1,ensure_ascii=False); print(res)
