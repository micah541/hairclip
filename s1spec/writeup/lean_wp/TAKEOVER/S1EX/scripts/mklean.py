"""write the scratch Lean file with the full certificate. python3 -I mklean.py cert.json out.lean"""
import json,sys
c=json.load(open(sys.argv[1])); L=lambda x:'['+', '.join(map(str,x))+']'
o='''/-! Scratch: kernel-cost measurement for the S1 existence certificate (S1EX). Delete after use. -/
set_option maxRecDepth 100000
namespace S1EScratch
abbrev Pol := List Int
def padd : Pol → Pol → Pol
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => Int.add x y :: padd a b
def smul (c : Int) : Pol → Pol
  | [] => []
  | x :: a => Int.mul c x :: smul c a
def pmul : Pol → Pol → Pol
  | [], _ => []
  | x :: a, b => padd (smul x b) (0 :: pmul a b)
def derAux (s : Int) : Nat → Pol → Pol
  | _, [] => []
  | n, x :: a => Int.mul (Int.mul s (Int.ofNat n)) x :: derAux s (n + 1) a
def der (s : Int) : Pol → Pol
  | [] => []
  | _ :: a => derAux s 1 a
def l1 : Pol → Int
  | [] => 0
  | x :: a => Int.add (Int.ofNat x.natAbs) (l1 a)
def ev1 : Pol → Int
  | [] => 0
  | x :: a => Int.add x (ev1 a)
/-- value at `-1` -/
def evm : Pol → Int
  | [] => 0
  | x :: a => Int.sub x (evm a)
structure Pc where (k m p q : Pol)
structure V4 where (a b c d : Int)
def rho2 : Int := %d
def b : Int := 2 ^ %d
def nu : Int := %d
def R : Int := 2 ^ %d
structure Df where (dk dm dp dq kk pp qq : Int)
def defect (x : Pc) : Df where
  dk := l1 (padd (der rho2 x.k) x.m)
  dm := l1 (padd (der (4 * rho2) x.m) x.p)
  dp := l1 (padd (der (rho2 * b) x.p) (smul (-1) (pmul x.k x.q)))
  dq := l1 (padd (padd (der (rho2 * b) x.q) (pmul x.k x.p)) [b * b])
  kk := l1 x.k
  pp := l1 x.p
  qq := l1 x.q
def stepOk (f : Df) (E W : V4) : Bool :=
  let n := nu * rho2
  let kR := f.kk + R
  decide (n * E.a + 2 * W.b + 2 * f.dk < n * W.a) &&
  decide (4 * n * E.b + 2 * W.c + 2 * f.dm < 4 * n * W.b) &&
  decide (n * b * E.c + 2 * (f.qq * W.a + kR * W.d) + 2 * f.dp < n * b * W.c) &&
  decide (n * b * E.d + 2 * (f.pp * W.a + kR * W.c) + 2 * f.dq < n * b * W.d) &&
  decide (W.a < R) && decide (W.b < R) && decide (W.c < R) && decide (W.d < R)
def stepsOk (f : Df) : V4 → List V4 → Bool
  | _, [] => true
  | E, W :: l => stepOk f E W && stepsOk f W l
def lastW : V4 → List V4 → V4
  | E, [] => E
  | _, W :: l => lastW W l
def joinOk (x y : Pc) : Bool := decide (ev1 x.k = evm y.k) && decide (ev1 x.m = evm y.m) && decide (ev1 x.p = evm y.p) && decide (ev1 x.q = evm y.q)
/-- one piece: data, defects bounded by supplied numbers is not needed: computed once, shared by the recursions -/
def pieceOk (x : Pc) (E : V4) (W : List V4) (E' : V4) (W' : List V4) : Bool :=
  (fun f : Df => match f with | ⟨a, b', c, d, e, g, h⟩ => stepsOk ⟨a, b', c, d, e, g, h⟩ E W && stepsOk ⟨a, b', c, d, e, g, h⟩ E' W') (defect x)
def run : List (Pc × List V4 × List V4) → V4 → V4 → Bool
  | [], _, _ => true
  | (x, W, W') :: l, E, E' => pieceOk x E W E' W' && run l (lastW E W) (lastW E' W')
def joins : List (Pc × List V4 × List V4) → Bool
  | [] => true
  | [_] => true
  | (x, _) :: (y, w) :: l => joinOk x y && joins ((y, w) :: l)
'''%(2**c['rho'],c['B'],c['nu'],c['B']-10)
vs=lambda ws:'['+', '.join('⟨'+', '.join(map(str,w))+'⟩' for w in ws)+']'
def dat(nm,P,W1,W2):
    global o
    ch=[]
    for i,(pc,a,b_) in enumerate(zip(P,W1,W2)):
        o+='def %s%d : Pc × List V4 × List V4 := (⟨%s⟩, %s, %s)\n'%(nm,i,',\n  '.join(map(L,pc)),vs(a),vs(b_)); ch.append('%s%d'%(nm,i))
    o+='def %s : List (Pc × List V4 × List V4) := [%s]\n'%(nm,', '.join(ch))
v=lambda w:'⟨'+', '.join(map(str,w))+'⟩'
mode=sys.argv[3]
dat('Pm',c['Pm'],c['Wm'],c['Ww'])
if mode=='full': dat('Pp',c['Pp'],c['Wp'],[[] for _ in c['Wp']])
if mode=='one': o+='set_option profiler true\ntheorem t0 : pieceOk Pm80.1 %s Pm80.2.1 %s Pm80.2.2 = true := by decide +kernel\n'%(v(c['Wm'][79][-1]),v(c['Ww'][79][-1]))
else: o+='set_option profiler true\ntheorem tm : run Pm %s %s = true := by decide +kernel\ntheorem tj : joins Pm = true := by decide +kernel\ntheorem tp : run Pp %s %s = true := by decide +kernel\ntheorem tjp : joins Pp = true := by decide +kernel\n#print axioms tm\n'%(v(c['Em']),v(c['Ew']),v(c['Ep']),v(c['Ep']))
o+='end S1EScratch\n'; open(sys.argv[2],'w').write(o)
