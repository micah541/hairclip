"""make falsified Lean copies: A = literals made false (one per row), B = objects changed. argv: dirA dirB"""
import sys,re
A,B=sys.argv[1:]
def ed(root,f,a,b,cnt=1):
    p=root+'/Hairclip/'+f; s=open(p,encoding='utf-8').read(); assert s.count(a)>=1,(f,a); s=s.replace(a,b,cnt); open(p,'w',encoding='utf-8').write(s); print(root[-1],f,a,'->',b)
E='E02S/Const.lean'
ed(A,E,'thOmega := 0.03125','thOmega := 0.04895'); ed(A,E,'SB := 3.595516625394099e-05','SB := 3.5955e-05'); ed(A,E,'GABN := 8.02859849189','GABN := 8.028426'); ed(A,E,'NH2R := 13.1084527671','NH2R := 13.06688')
ed(A,E,'R143 := 14.343002687670674','R143 := 14.3')
ed(A,'ModM/Const.lean','m00hi := 3.3456460019428195807','m00hi := 3.34564599')
ed(A,'EIS/Const.lean','MU1 := 0.1555226466184065','MU1 := 0.1556'); ed(A,'EIS/Const.lean','CF3 := 0.4250172318807444','CF3 := 0.425'); ed(A,'EIS/Const.lean','IR_d300 := 3.000934511423112','IR_d300 := 3.00093')
ed(A,'LemmaU/QHLink.lean','C_eta := 1.3376e1','C_eta := 1.335e1'); ed(A,'LemmaU/QHLink.lean','Kraw_22 := 2.314163042e4','Kraw_22 := 2.31415e4')
ed(A,'SAD1/NumD1.lean','|coefA p| ≤ 1.0000000277785e0','|coefA p| ≤ 0.9999999999e0'); ed(A,'SAD1/NumD1.lean',' ≤ 3.9361706117494e-18',' ≤ 3.9355e-18')
ed(A,'SA/Consts.lean','def chiC0 : ℝ := 3.948644210952588e-19','def chiC0 : ℝ := 3.94e-19')
ed(B,'GraphOpDefs.lean','+ c300 Ji al k m p q u0 u1 * u2 ^ 3','+ 1.01 * c300 Ji al k m p q u0 u1 * u2 ^ 3'); ed(B,'GraphOpDefs.lean','def d300 (k m p q U0 U1 : ℝ) : ℝ := Cof','def d300 (k m p q U0 U1 : ℝ) : ℝ := 1.001 * Cof')
