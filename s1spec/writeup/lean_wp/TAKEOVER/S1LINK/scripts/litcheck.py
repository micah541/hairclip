"""Typed literals against the Lean text (run after summary.py; output out/litcheck.json, group 'litcheck').
(a) every definition the scripts retype or whose range/shape is hand-coded is compared with the snapshot scripts/lean_snapshot.json (comment-free, white space collapsed):
    any later edit in Lean gives FAIL.  `litcheck.py --write` makes a new snapshot (to be done only after reading the change).
(b) every literal typed in a script appears as the `lean` value of a row: it is parsed out of the Lean text here and compared exactly with that row."""
import sys,os,re,json,hashlib; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from leanx import strip_comments,ROOT
HERE=os.path.dirname(os.path.abspath(__file__)); OUT=os.path.join(HERE,'..','out','')
DEFS={'Shrinker.lean':'Shrinker T nu k m p q sigma X0 D rayY rayH turning','DefsCutoff.lean':'xIR0 xIR1 xOR0 xOR1 smooth7Poly smooth7 zeta blendW dpsi psi wW rho phi dphi chi32 chi xChi0 xChi1',
 'DefsEnergy.lean':'yShift psi2 SlowData','HandOff.lean':'alpha1','Defs2Far.lean':'gU cU pExp dProf sDer','M1Tip.lean':'TipS','Glue/GS2Boot.lean':'GS2Cells GS2Sups','Glue/RegOpenField.lean':'ArmEndS ArmRampS',
 'Glue/TipRayCompare.lean':'ArmCoreS','SA/Consts.lean':'ws19','SA/Hyp.lean':'DProfFacts','SAD1/ChartTrue.lean':'TipEncl tipLo tipHi dProfC DProfFactsC','ModM/FFields.lean':'AGL','ModM/Statement.lean':'NumMod','ModM/E0Facts.lean':'NumModE0','E02S/Spectral.lean':'NumSpectral',
 'FluxM/Num.lean':'ShellProfNum dShI PShI P2sqSh','Flux3/Window.lean':'FluxShellNumW','Flux3/ShellNum.lean':'FluxShellNum','TipRay/ChartNum.lean':'Pj ChartNum','F3Def/Def.lean':'T0 cF LF aOf bOf f3Half f3Of IsF3Def','F3Def/Bump.lean':'bump eta1 eta3',
 'ModM/NlPairDefs.lean':'*','ModM/HDefs.lean':'*','LemmaU/PUQLinkL.lean':'QLinkL','LemmaU/QLinkOuter.lean':'QLinkOuter','LemmaU/NumUHair.lean':'NumUHair','LemmaU/Weight.lean':'*','LemmaU/Profile.lean':'*','LemmaU/QHDefs.lean':'*','LemmaU/QHOuter.lean':'*',
 'SAD1/NumD1.lean':'*','SAD1/NumD1L2.lean':'*','HJWN/Defs.lean':'*','Cells/Statement.lean':'*','Main/StatementL.lean':'*','Main/StatementPi.lean':'*'}
def defs(f):
    s=strip_comments(open(ROOT+f,encoding='utf-8').read()); D={}
    for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|irreducible|private|protected)\s+)*(?:structure|def|abbrev)\s+([^\s({:\[]+)(.*?)(?=^\S|\Z)',s,re.M|re.S): D.setdefault(m[1],[]).append(' '.join(m[0].split()))
    return D
def current():
    o={}
    for f,ns in DEFS.items():
        if not os.path.exists(ROOT+f): o[f]='FILE MISSING'; continue
        D=defs(f); 
        for n in (sorted(D) if ns=='*' else ns.split()): o[f+':'+n]=D.get(n,'MISSING')
    return o
NUM=r'([-0-9.e/^() *]+?)'
def val(s):
    s=s.strip(); s=re.sub(r'\(([^():]*):[^()]*\)',r'\1',s)
    def f(z): return repr(str(Fr(z)))
    e=re.sub(r'\d+(?:\.\d+)?(?:e-?\d+)?',lambda m:'F(%r)'%m[0],s).replace('^','**'); return eval(re.sub(r"\*\*\s*F\('(\d+)'\)",r'**\1',e),{'F':Fr})
g2,arm='Glue/GS2Boot.lean:','Glue/RegOpenField.lean:'; core='Glue/TipRayCompare.lean:ArmCoreS'; tc='SAD1/ChartTrue.lean:'
ROW=[('TipEncl.lo',tc+'tipLo',r':= (.*)$'),('TipEncl.hi',tc+'tipHi',r':= (.*)$'),('TipS.turning_ge','M1Tip.lean:TipS',r'turning_ge : \(([\d.]+) : ℝ\) ≤'),('TipS.X0_le','M1Tip.lean:TipS',r'X0_le : S\.X0 ≤ ([\d.]+)'),('TipS.X0_nonneg','M1Tip.lean:TipS',r'X0_nonneg : (0) ≤ S\.X0'),
 ('TipS.k0_ge','M1Tip.lean:TipS',r'k0_ge : \(([\d.]+) : ℝ\) ≤ S\.k 0'),('TipS.D_le','M1Tip.lean:TipS',r'D_le : S\.D ≤ ([\d.]+)'),('ArmEndS.rayY(Gamma 60)',arm+'ArmEndS',r':= (57) ≤ S\.rayY \(S\.Γ 60\)'),('ArmEndS.|rayH(T 60)|',arm+'ArmEndS',r'\|S\.rayH \(S\.T 60\)\| ≤ ([\d /]+)$'),
 ('ArmRampS.rayY(Gamma)<=13.25 on [0,15]',arm+'ArmRampS',r'Icc \(0 : ℝ\) 15, S\.rayY \(S\.Γ x\) ≤ ([\d.]+)\)'),('ArmRampS.rayY(T)>=0.99',arm+'ArmRampS',r'Icc \(15 : ℝ\) 60, ([\d.]+) ≤ S\.rayY'),('ArmRampS.|rayH(T)|<=0.1',arm+'ArmRampS',r'\|S\.rayH \(S\.T x\)\| ≤ ([\d.]+)$'),
 ('ArmCoreS.|k|',core,r'Icc \(28 : ℝ\) 60, \|S\.k x\| ≤ (\S+)'),('ArmCoreS.|k_x|',core,r'\|deriv S\.k x\| ≤ (\S+)'),('ArmCoreS.|rayH(T)|',core,r'\|S\.rayH \(S\.T x\)\| ≤ (\S+)'),('ArmCoreS.|rayY(Gamma)-(x-yShift)|',core,r'\(x - yShift\)\| ≤ (\S+)$'),
 ('GS2Cells',g2+'GS2Cells',r'≤ (\S+)$')]+[('GS2Sups.%s %s'%(a,b),g2+'GS2Sups',r'Icc \(%s : ℝ\) %s,[^)]*%s x\| ≤ ([^\s)]+)'%(l,h,re.escape(c))) for b,l,h in (('[8,16.25]','8',r'16\.25'),('[16.25,60]',r'16\.25','60')) for a,c in (('|k|','S.k'),('|psi3|','D.psi3'),('|h2|','D.h2'))]+[
 ("GS2Sups.|psi3'|",g2+'GS2Sups',r'\|deriv D\.psi3 x\| ≤ ([^\s)]+)'),("GS2Sups.|h2'|",g2+'GS2Sups',r'\|deriv D\.h2 x\| ≤ ([^\s)]+)')]+[
 ('ShellProfNum.dDint[%d]'%i,'FluxM/Num.lean:dShI',r'!\['+r'[^,\]]+, '*i+r'([^,\]]+)[,\]]') for i in range(5)]+[('ShellProfNum.Pint[%d]'%i,'FluxM/Num.lean:PShI',r'!\['+r'[^,\]]+, '*i+r'([^,\]]+)[,\]]') for i in range(3)]+[('ShellProfNum.P2sq','FluxM/Num.lean:P2sqSh',r':= (\S+)$')]
CONST=[('Defs2Far.lean:cU',Fr(816,625)),('Defs2Far.lean:gU',Fr(361147)),('Defs2Far.lean:pExp',Fr(5123,5000)),('DefsEnergy.lean:yShift',Fr(22490776515,10**10)),('HandOff.lean:alpha1',Fr(3,20000)),('SA/Consts.lean:ws19',Fr(1,524288)),('DefsCutoff.lean:xIR0',Fr(41,4)),('DefsCutoff.lean:xIR1',Fr(65,4)),
 ('DefsCutoff.lean:xOR0',Fr(57)),('DefsCutoff.lean:xOR1',Fr(60)),('ModM/FFields.lean:AGL',Fr('0.983055791092600994574013384408317506313323974609375')),('F3Def/Def.lean:T0',Fr(2884857583980813,281474976710656))]
if __name__=='__main__':
    C=current(); SN=os.path.join(HERE,'lean_snapshot.json'); rows=[]
    if '--write' in sys.argv: json.dump(C,open(SN,'w'),indent=0,ensure_ascii=False,sort_keys=True); print('snapshot written',len(C),'missing',[k for k,v in C.items() if v in('MISSING','FILE MISSING')]); sys.exit()
    S=json.load(open(SN)); bad=[k for k in sorted(set(S)|set(C)) if S.get(k)!=C.get(k)]; mis=[k for k,v in C.items() if v in('MISSING','FILE MISSING')]
    rows.append(dict(field='litcheck.snapshot',own_lo=None,own_hi=None,lean=None,sense='=',status='FAIL' if bad or mis else 'PASS',note='%d definitions equal to the snapshot; changed: %s; missing: %s'%(len(C)-len(bad),bad,mis)))
    R={r['field']:r for r in json.load(open(OUT+'SUMMARY.json'))['rows']}; T=lambda k:C[k][0]; n=0; er=[]
    for f,d,rx in ROW:
        m=re.search(rx,T(d))
        if not m or f not in R: er.append((f,'no match' if not m else 'no row')); continue
        v=val(m[1]); w=re.sub(r'\[?(\S+?) \+/-.*',r'\1',R[f]['lean']); w=Fr(w); n+=1
        if abs(v-w)>abs(v)*Fr(1,10**16): er.append((f,str(v),R[f]['lean']))
    rows.append(dict(field='litcheck.typed row literals',own_lo=None,own_hi=None,lean=None,sense='=',status='FAIL' if er else 'PASS',note='%d row values equal to the number parsed from Lean (row value stored with 18 digits); errors: %s'%(n,er)))
    er=[(k,T(k)) for k,v in CONST if val(re.search(r':= (.*)$',T(k))[1])!=v]
    rows.append(dict(field='litcheck.typed constants',own_lo=None,own_hi=None,lean=None,sense='=',status='FAIL' if er else 'PASS',note='%d shared constants equal; errors: %s'%(len(CONST),er)))
    for r in rows: print(r['status'],r['field'],r['note'][:600])
    json.dump(dict(group='litcheck',rows=rows,snapshot_sha256=hashlib.sha256(open(SN,'rb').read()).hexdigest()),open(OUT+'litcheck.json','w'),indent=1,ensure_ascii=False)
