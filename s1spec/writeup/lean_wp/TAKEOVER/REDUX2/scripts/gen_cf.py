"""Literal table for the cf premise (L/Redux2/CfTable.lean) from the certified coefficients S1FINE/out5/e02_cf.json, plus the exact check of the polynomial inequality."""
import json,re,sys,os
from fractions import Fraction as Fr
T=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); R=T.split('/s1spec/')[0]
rows=json.load(open(T+'/S1FINE/out5/e02_cf.json')); rows=rows['rows'] if isinstance(rows,dict) else rows
def up(s):
    m=re.match(r'\[(\S+) \+/- (\S+)\]',s); return Fr(m[1])+Fr(m[2])
def rnd(x,n=5):      # upward, n significant digits
    e=0
    while x*Fr(10)**e<10**(n-1): e+=1
    v=x*Fr(10)**e; k=-(-v.numerator//v.denominator); return k,e
src=open(R+'/lean/CWFlow/Hairclip/E02S/Const.lean',encoding='utf-8').read(); CF={m[1]:Fr(m[2].strip('()')) for m in re.finditer(r'(CF\d_\d{3}) := ([\d.e\-+()]+)',src)}
assert len(CF)==140,len(CF)
L={}
for r in rows:
    m=re.match(r'NumE0T.cf (CF\d_\d{3})/2$',r['field']); h=up(r['own_hi']); k,e=rnd(h*Fr(10001,10000)); L[m[1]]=(k,e)
val=lambda n:Fr(L[n][0])/Fr(10)**L[n][1]
mono=[(i,j,l) for i in range(4) for j in range(4) for l in range(3) if 3-l<=i+j<=3]; assert len(mono)==20
shifts={}
for q in range(7):
    room={c:CF['CF%d_%d%d%d'%((q,)+c)]/2-val('CF%d_%d%d%d'%((q,)+c)) for c in mono}
    for c in mono:
        if room[c]<0:
            i,j,l=c; assert i+j==3,(q,c)
            for d,nm in (((i-1,j,l),0),((i,j-1,l),1)):
                if d in room and room[d]+room[c]/100>=0: room[d]+=room[c]/100; room[c]=Fr(0); shifts[q,c]=d; break
            else: raise SystemExit('no room %s %s %.3g'%(q,c,room[c]))
print('polynomial inequality: exact, %d shifts'%len(shifts), 'smallest room/coefficient %.3g'%min(float(room[c]/CF['CF%d_%d%d%d'%((q,)+c)]) for c in mono if (q,c) not in shifts))
if __name__=='__main__' and 'write' in sys.argv:
    o=['/-- Row `6 i + ...`: bound of the coefficient of `h₀^i h₁^j h₂^l` on region `q` (upper ends of the certified values, 5 digits). -/','def cfLit : Fin 7 → ℕ → ℕ → ℕ → ℝ']
    for q in range(7):
        for c in mono: k,e=L['CF%d_%d%d%d'%((q,)+c)]; o.append('  | %d, %d, %d, %d => %de-%d'%((q,)+c+(k,e)))
    o.append('  | _, _, _, _ => 0'); open(sys.argv[2],'w').write('\n'.join(o)+'\n')
