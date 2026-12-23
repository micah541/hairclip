import sys,re; sys.path.insert(0,sys.argv[1]+'/ic2/scripts'); import litcheck,glob,os
from leanx import strip_comments,ROOT
want='TipEncl TipS ArmEndS ArmRampS ArmCoreS GS2Cells GS2Sups ChartNum DProfFacts DProfFactsC NumSpectral NumMod NumModE0 NumNl0 HJWCertN NumEIW NumEIT E02Num NumE0T NumE0N NumE02T NumGard NumModFF ShellProfNum FluxShellNum NumD1 NumD1L2 QLinkL QLinkOuter NumUHair CellsCert'.split()
for f in glob.glob(ROOT+'**/*.lean',recursive=True):
    t=open(f,encoding='utf-8').read()
    if not any(re.search(r'\b(structure|def)\s+%s\b'%w,t) for w in want): continue
    D=litcheck.defs(os.path.relpath(f,ROOT))
    for w in want:
        for s in D.get(w,[]):
            for m in re.finditer(r'(\S+) :(?!=)[^:]*?(Integrable|IntegrableOn|IntervalIntegrable|ContDiff\w*|Continuous\w*|Measurable\w*|Differentiable\w*)\b[^:]{0,60}',s): print(w,m[1],m[0][:170])
