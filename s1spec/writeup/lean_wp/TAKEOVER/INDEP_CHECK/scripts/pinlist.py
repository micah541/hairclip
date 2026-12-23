"""write PIN_LIST.json: sha256 of scripts, outputs, Lean inputs, step-3 inputs, and of the scratch data with the command that regenerates it"""
import os,json,hashlib,glob
D=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); S='/home/claude/s1spec/indep_check_scratch/'; L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
H=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest(); lean=set()
SK=('SUMMARY.json','nl0_rem_near.json')
for f in glob.glob(D+'/out/*.json'): lean|=set(((json.load(open(f)).get('versions') or {}).get('lean') or {}))
import sys; sys.path.insert(0,D+'/scripts'); import litcheck; lean|={os.path.relpath(litcheck.ROOT+f,L) for f in litcheck.DEFS}
J=json.load(open(D+'/out/SUMMARY.json'))
o=dict(note='slim pin list of INDEP_CHECK; run with python3 -I; paths relative to this directory unless absolute',code_all=J.get('code_all'),total=J['total'],
 scripts={os.path.relpath(f,D):H(f) for f in sorted(glob.glob(D+'/scripts/*.py')+[D+'/scripts/lean_snapshot.json'])},
 out={os.path.relpath(f,D):H(f) for f in sorted(glob.glob(D+'/out/*.json'))},
 docs={f:H(D+'/'+f) for f in ('REPORT.md','SCOPE.md')},
 inputs_lean={f:H(L+f) for f in sorted(lean)},inputs_step3={f:H(f) for f in ('/home/claude/s1spec/step3/inA5.txt','/home/claude/s1spec/step3/outA5.txt')},
 data_not_copied={S+f:dict(sha256=H(S+f),bytes=os.path.getsize(S+f),regenerate=c) for f,c in (('prof.pkl','python3 -I scripts/prof.py'),('prof2.pkl','python3 -I scripts/prof.py 1200 165 prof2.pkl 170'),('adj4.pkl','python3 -I scripts/f3orig.py  (after prof.pkl)'))},
 run_order=[l.split(' ',1)[1].strip() for l in open(S+'regen.txt')]+['summary.py','litcheck.py','coverage.py','fill_report.py','pinlist.py'])
json.dump(o,open(D+'/PIN_LIST.json','w'),indent=1); print({k:len(v) for k,v in o.items() if hasattr(v,'__len__')})
