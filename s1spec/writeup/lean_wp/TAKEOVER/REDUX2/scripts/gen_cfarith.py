"""Generates the seven numeral lemmas cfA0..cfA6 of L/Redux2/CfTable.lean (exact data of gen_cf.py)."""
import os,sys,re; sys.argv=['x']; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
import gen_cf as G
lit={m[1]:m[2] for m in re.finditer(r'(CF\d_\d{3}) := ([\d.e\-+()]+)',G.src)}
body=open(G.R+'/lean/CWFlow/Hairclip/E02S/NumE0T.lean',encoding='utf-8').read()
mon=lambda c:'a ^ %d * b ^ %d * c ^ %d'%c
o=[]
P=[('3 0','a ^ 3'),('2 1','(a ^ 2 * b)'),('1 2','(a * b ^ 2)'),('0 3','b ^ 3')]
def lhs(q):
    f=lambda i,j,l:'%de-%d'%G.L['CF%d_%d%d%d'%(q,i,j,l)]
    c=lambda l:' + '.join('%s * %s'%(f(int(s[0]),int(s[2]),l),m) for s,m in P)
    d=lambda l:'(%s * a ^ 2 + %s * (a * b) + %s * b ^ 2)'%(f(2,0,l),f(1,1,l),f(0,2,l))
    return '(%s)\n      + (%s\n        + %s) * c\n      + (%s\n        + %s\n        + (%s * a + %s * b)) * c ^ 2'%(c(0),c(1),d(1),c(2),d(2),f(1,0,2),f(0,1,2))
for q in range(7):
    s=body.split('def cfSum%d '%q)[1].split(':=',1)[1].split('\n\n')[0].split('/--')[0].split('\ndef')[0]
    s=re.sub(r'C\.(CF\d_\d{3})',lambda m:lit[m[1]],s); s=re.sub(r'\|h([012])\|',lambda m:'abc'[int(m[1])],s).strip()
    hy=[]
    for c in G.mono:
        if (q,c) in G.shifts:
            d=G.shifts[q,c]; k=0 if d[0]<c[0] else 1; hy.append('s%d %d %d %d'%((k,)+d))
        hy.append('m %d %d %d'%c)
    o.append('''theorem cfA%d {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.01) (hb : 0 ≤ b) (hb' : b ≤ 0.01) (hc : 0 ≤ c) :
    %s
      ≤ 1 / 2 * (%s) := by
  have m := mon_nn ha hb hc
  have s0 := mon_a ha ha' hb hc
  have s1 := mon_b ha hb hb' hc
  linarith [%s]
'''%(q,lhs(q),s,', '.join(hy)))
p=G.R+'/lean/CWFlow/Hairclip/Redux2/CfTable.lean'; t=open(p,encoding='utf-8').read()
i=t.index('/-- The polynomial inequality behind the literals. -/'); t0,t1=t[:i],t[i:]
head=t1.split('  have m : ∀ i j l')[0]
pre='''theorem mon_nn {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i j l : ℕ) : 0 ≤ a ^ i * b ^ j * c ^ l := by positivity
theorem mon_a {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.01) (hb : 0 ≤ b) (hc : 0 ≤ c) (i j l : ℕ) :
    a ^ (i + 1) * b ^ j * c ^ l ≤ 0.01 * (a ^ i * b ^ j * c ^ l) := by
  have := mul_le_mul_of_nonneg_right ha' (mon_nn ha hb hc i j l); rw [pow_succ]; linarith
theorem mon_b {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 0.01) (hc : 0 ≤ c) (i j l : ℕ) :
    a ^ i * b ^ (j + 1) * c ^ l ≤ 0.01 * (a ^ i * b ^ j * c ^ l) := by
  have := mul_le_mul_of_nonneg_right hb' (mon_nn ha hb hc i j l); rw [pow_succ]; linarith

'''
end='''  have ea := abs_of_nonneg ha
  have eb := abs_of_nonneg hb
  have ec := abs_of_nonneg hc
  fin_cases q
'''+''.join('''  · have h := cfA%d ha ha' hb hb' hc
    show _ ≤ 1 / 2 * cfSum%d e02C a b c
    unfold cfSum%d; rw [ea, eb, ec]; exact h
'''%(q,q,q) for q in range(7))+'end CWFlow.Hairclip.Redux2\n'
open(p,'w',encoding='utf-8',newline='\n').write(t0+pre+'\n'.join(o)+'\n'+head+end); print('ok')
