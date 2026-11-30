#!/usr/bin/env python3
"""RM6: textual identity of the M3b statements with their originals after the declared substitutions; snapshot=live; dependency hashes."""
import re,sys,json,hashlib
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'
SN='/home/claude/s1spec/writeup/lean_wp/UNITM_M3b/snap/'
def body(path,name):
    s=open(path,encoding='utf-8').read()
    m=re.search(r'\ndef '+re.escape(name)+r' : Prop :=\n(.*?)\n\n',s,re.S)
    assert m,name
    return ' '.join(m.group(1).split())
res={}
a=body(SN+'E0Mod2.lean','E0_mod_hair2_statement'); b=body(L+'ModM/E02Hair.lean','E0_mod_hair_statement')
res['E0_mod_hair2 = orig + NumModFF']=(a.replace(' → NumModFF S D modC →',' →')==b) and a.count('NumModFF')==1
a=body(SN+'E02Block2.lean','E02_hair_block2_statement'); b=body(L+'ModM/E02Block.lean','E02_hair_block_statement')
res['block2 = block with ModHairNum2']=(a.replace('ModHairNum2','ModHairNum')==b) and a.count('ModHairNum2')==1
c=body(L+'E02S/Statement.lean','E02_hair_statement')
res['block2 = E02_hair_statement + Bf + ModHairNum2']=(a.replace('(B Bf : Finset ℝ)','(B : Finset ℝ)').replace(' → ModHairNum2 S D B Bf →',' →')==c)
sh=lambda p: hashlib.sha256(open(p,'rb').read()).hexdigest()
sums=dict((l.split()[1],l.split()[0]) for l in open(SN+'SHA256SUMS'))
res['snap=live']={f:(sh(SN+f)==h and (not f.endswith('.lean') or sh(L+'ModM/'+f)==h)) for f,h in sums.items()}
M3='/home/claude/s1spec/writeup/lean_wp/UNITM_M3/snap/'
res['M3 four unchanged']={f:sh(M3+f)==sh(L+'ModM/'+f) for f in ('Exports2.lean','E02Block.lean','M3Lemmas.lean','E2Mod.lean')}
json.dump(res,open(sys.argv[1],'w'),indent=1,ensure_ascii=False); print(json.dumps(res,indent=1,ensure_ascii=False))
