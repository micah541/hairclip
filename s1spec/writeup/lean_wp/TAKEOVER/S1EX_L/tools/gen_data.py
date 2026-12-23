"""Write the Lean data files of S1Ex from the frozen certificate. python3 -I gen_data.py
Untrusted: everything it writes is re-checked by the Lean kernel."""
import sys,json,hashlib,os
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'../../S1EX/scripts'))
import check
fn=os.path.join(H,'../out/cert_trunc.json'); SHA='510af8f6aee6256cd7f409a5fa9f46f945a163b7b380aab511c37e2a34589c52'
raw=open(fn,'rb').read(); assert hashlib.sha256(raw).hexdigest()==SHA
c=json.loads(raw); assert (c['rho'],c['B'],c['nu'],c['npc'])==(3,150,4,115)
OUT=os.path.join(H,'../../../../../../lean/CWFlow/Hairclip/S1Ex')
L=lambda x:'['+', '.join(map(str,x))+']'
v=lambda w:'⟨'+', '.join(map(str,w))+'⟩'
vs=lambda ws:'['+', '.join(map(v,ws))+']'
l1=check.l1
def df(pc): return check.defect(pc,3,150)+[l1(x) for x in pc]
NC=4; cuts=[0,29,58,87,115]
def wr(nm,s): open(os.path.join(OUT,nm),'w',newline='\n').write(s)
ctr=[]
for t,P,runs in (('M','Pm',(('m','Em','Wm'),('w','Ew','Ww'))),('P','Pp',(('p','Ep','Wp'),))):
    for ch in range(NC):
        lo,hi=cuts[ch],cuts[ch+1]
        s='import CWFlow.Hairclip.S1Ex.Check\n\n/-!\n# S1Ex: certificate data, polynomials P%s, pieces %d–%d (generated)\n\n`tools/gen_data.py` from `S1EX_L/out/cert_trunc.json`, sha256 `%s`.\n-/\n\nnamespace CWFlow.Hairclip.S1Ex.Data\n\n'%('⁻' if t=='M' else '⁺',lo,hi-1,SHA)
        for i in range(lo,hi):
            pc=c[P][i]; s+='def p%s%d : Piece :=\n  (⟨%s⟩,\n   %s)\n'%(t,i,',\n    '.join(map(L,pc)),v(df(pc)))
        s+='def P%s%d : List Piece :=\n  [%s]\n'%(t,ch,', '.join('p%s%d'%(t,i) for i in range(lo,hi)))
        for r,E,W in runs:
            s+='def W%s%d : List (List V4) :=\n  [%s]\n'%(r,ch,',\n   '.join(vs(c[W][i]) for i in range(lo,hi)))
            s+='def E%s%d : V4 := %s\n'%(r,ch,v(c[E] if ch==0 else c[W][lo-1][-1]))
            if ch==NC-1: s+='def E%s%d : V4 := %s\n'%(r,NC,v(c[W][-1][-1]))
        s+='\ntheorem defs_%s%d : defsOk P%s%d = true := by decide +kernel\n'%(t,ch,t,ch)
        for r,E,W in runs: s+='theorem run_%s%d : run P%s%d W%s%d E%s%d = true := by decide +kernel\n'%(r,ch,t,ch,r,ch,r,ch)
        s+='\nend CWFlow.Hairclip.S1Ex.Data\n\n'
        for x in ['defs_%s%d'%(t,ch)]+['run_%s%d'%(r,ch) for r,_,_ in runs]:
            s+="/-- info: 'CWFlow.Hairclip.S1Ex.Data.%s' %s -/\n#guard_msgs in\n#print axioms CWFlow.Hairclip.S1Ex.Data.%s\n"%(x,'does not depend on any axioms' if x[0]=='d' else 'depends on axioms: [propext]',x)
        wr('Data%s%d.lean'%(t,ch),s)
print('ok')
