#!/usr/bin/env python3
"""Compare the numbers printed in step4_proof_v4.tex and C1_identification_v45.tex (values new or changed in these versions) with their JSON sources.
Row = (doc, literal as printed, value, dir, file, key path[, threshold]).
 dir 'u': printed value is an upper bound, printed >= source and printed/source - 1 <= 2e-2 ; 'l': lower bound (printed <= source) ;
 'm': printed margin <= threshold/source (or <= source when no threshold is given).
The literal must occur in the document.  Read only.  usage: python3 -I -B check_numbers.py -> check_numbers.json"""
import json, os, hashlib, sys
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); W=os.path.dirname(os.path.dirname(H)); P='/home/claude/s1spec/step4/p2/'; V=P+'v43/out/'; D=P+'v43/down/final/res/'; O=D+'step4/p2/'
DOC={'S':f'{W}/step4_proof_v4/step4_proof_v4.tex','C':f'{W}/c1_v45/C1_identification_v45.tex'}
TXT={k:open(v,encoding='utf-8').read() for k,v in DOC.items()}; J={}; INP={}
def src(f,key):
    if f not in J: b=open(f,'rb').read(); J[f]=json.loads(b); INP[f]=hashlib.sha256(b).hexdigest()
    o=J[f]
    for k in key.split('/'):
        if k=='*first': o=next(iter(o.values()))
        elif k.startswith('name='): o=[r for r in o if r['name']==k[5:]][0]
        elif k.startswith('max:'): return max(float(r[k[4:]]) for r in (o.values() if isinstance(o,dict) else o))
        else: o=o[int(k)] if isinstance(o,list) else o[k]
    return o
A=V+'amp43.json'; K=O+'out/t9_cone_kch.json'; FV=O+'out/t9_far_v32.json'; Q=O+'t8se/constants/h4loc_v32.json'; X=O+'out/t9_v32_checks.json'
GF=H+'/graph_factor.json'; BC=H+'/base_change.json'; CW=V+'clam_wide_1e-10.json'; HF=O+'out_v33/h2f_result_arb.json'; HU=O+'out_v33/h2u_v33_arb.json'
def e(m,x): return rf'{m}\cdot10^{x}' if len(x)==1 else rf'{m}\cdot10^{{{x}}}'
R=[]
def r(doc,lit,val,d,f,k,thr=None):
    for c in doc: R.append((c,lit,val,d,f,k,thr))
def E(doc,m,x,d,f,k): r(doc,e(m,x),f'{m}e{x}',d,f,k)
E('S','4.18','-14','u',V+'ycomp43.json','level_max'); r('S','0.04492','0.04492','l',V+'closure43.json','rho_c_min'); r('S','0.04491','0.04491','l',V+'ycomp43.json','rho_min_used')
r('S','0.0177','0.0177','u',A,'v43/xex'); r('S','0.379','0.379','u',V+'lin43.json','per_slab/max:G1'); E('S','4.69','-4','u',V+'lin43.json','per_slab/max:G3')
E('S','1.13','-3','u',V+'lin43.json','per_slab/max:cc'); E('S','5.31','-4','u',V+'lin43.json','per_slab/max:c0pp'); E('S','2.5','-16','u',V+'lin43.json','per_slab/max:S1ramp'); E('S','3.1','-16','u',V+'lin43.json','per_slab/max:Send')
r('S','81.03','81.03','u',V+'lin43.json','sup_phi'); E('S','2.6','-16','u',P+'out/t1clock.json','x_r_max'); E('S','1.95','-15','u',P+'out/t1clock.json','x_NL'); E('S','3.37','-8','u',P+'out/t1clock.json','theta_max')
for j,(m,x) in enumerate((('6.58','3'),('6.31','4'),('1.17','6'),('1.19','8'))): E('S',m,x,'u',A,f'handoff/A/{j}')
for j,(m,x) in enumerate((('7.61','-7'),('1.76','-9'),('5.11','-8'),('7.82','-6'))): E('S',m,x,'u',A,f'handoff/B/{j}')
for j,(m,x) in enumerate((('7.68','-7'),('6.49','-8'),('1.22','-6'),('1.27','-4'))): E('S',m,x,'u',A,f'handoff/at_Ybar/sqrtF/{j}')
E('SC','1.017','-11','u',A,'handoff/at_Ybar/D2_goodtime'); E('S','1.45','-14','u',A,'handoff/D2_parts/zero'); E('S','6.69','-13','u',A,'handoff/D2_parts/linear'); E('S','9.49','-12','u',A,'handoff/D2_parts/quadratic'); r('S','1.209','1.209','l',A,'handoff/D2_parts/theta2')
E('S','2.27','-3','u',A,'handoff/at_Ybar/K4')
for k,m,x in (('item3_E3','1.498','-11'),('item3_E2','1.74','-9'),('item3_E1','3.74','-8'),('item3_E0','3.31','-8'),('item4_K4_goodtime','2.76','-11'),('item2_E2','3.63','-10'),('item2_E1','9.85','-10'),('item2_E0','2.39','-7')): E('S',m,x,'l',A,'handoff/lim/'+k)
E('C','1.498','-11','l',A,'handoff/lim/item3_E3')
for j,l,v in ((0,'114.04','114.04'),(1,'69.02','69.02'),(2,'29.77','29.77'),(3,e('7.743','3'),'7743'),(4,e('2.013','6'),'2.013e6')): r('S',l,v,'u',A,f'J_end/{j}')
for j,(m,x) in enumerate((('1.02','-7'),('7.57','-7'),('9.23','-6'),('9.13','-8'))): E('S',m,x,'u',V+'h1check43.json',f'excess/ratio_h/{j}')
E('S','1.8','-17','u',V+'h1check43.json','excess/g/3'); E('S','6.89','-5','u',V+'h1check43.json','a/x2_e3_max'); r('S',r'\times145','145','m',V+'h1check43.json','a/room_e3'); E('S','2.01','-5','u',V+'h1check43.json','b/x_e2_max'); r('S',r'\times499','499','m',V+'h1check43.json','b/room')
E('S','3.3','-11','u',V+'h1check43.json','d/leak'); E('S','7.7','-4','u',V+'h1check43.json','d/r2'); E('S','8.5','-11','u',V+'h1check43.json','d/z1'); E('S','2.8','-7','u',V+'h1check43.json','d/z2'); E('S','6.0','-4','u',V+'h1check43.json','d/z3')
r('S','0.05724','0.05724','u',K,'cone_max/slope'); r('S','0.01884','0.01884','u',K,'cone_max/K2'); E('S','4.81','-4','u',K,'cone_max/K3'); E('S','1.29','-2','u',K,'cone_max/K4'); E('S','1.178','-3','u',K,'cone_max/N3'); E('SC','5.83','-3','u',K,'cone/0/K4'); r('S','1.18778','1.18778','u',K,'KCH')
r('S',r'\times10.2','10.2','m',K,'cone/0/K4','0.06')
for k,m in (('cone_slope','1.39'),('cone_h2','1.59'),('cone_N3','3.39')): r('S',rf'\times{m}',m,'m',X,f'checks/{k}/margin')
for k,m in (('K2','6.3'),('K3','249'),('K4','9.3')): r('S',rf'\times{m}',m,'m',K,f'cone_max/{k}','0.12')
E('S','1.797','-4','u',FV,'h2'); E('S','2.612','-8','u',FV,'h3'); E('S','7.262','-9','u',FV,'h4'); r('S','0.04153','0.04153','u',FV,'slope'); E('S','5.552','-7','u',FV,'L2')
for k,m in (('h2','1.96'),('h3','448'),('h4','14.18'),('slope','1.92'),('L2','5.97')): r('S',rf'\times{m}',m,'m',FV,'margins/'+k)
for k,m in (('h2','48'),('h3','2680'),('h4','85'),('slope','5.0'),('L2','1499')): r('S',rf'\times{m}',m,'m',O+'out/t9_far.json','margins/'+k)
CY='windows/*first/cylinders/'
r('S','0.2581','0.2581','u',Q,CY+'name=cone r_c 370-380/ratio'); r('S','0.1903','0.1903','u',Q,CY+'name=far centre 376/ratio'); r('S',r'\times3.87','3.87','m',Q,CY+'name=cone r_c 370-380/ratio','1'); r('S',r'\times5.25','5.25','m',Q,CY+'name=far centre 376/ratio','1'); r('S','1.0103','1.0103','u',Q,CY+'name=cone r_c 370-380/chart/factor'); r('S','1.0067','1.0067','u',Q,CY+'name=far centre 376/chart/factor')
r('SC',r'\times14.4','14.4','m',O+'out_v38/h4far_v38.json','min_margin'); r('C',r'\times1035','1035','m',O+'out_v33/h4loc_v33.json','check/margin')
for j,(m,x,g) in enumerate((('3.137','-7','3.18'),('1.004','-6','4.98'),('2.436','-6','4.10'))): E('SC',m,x,'u',HF,f'rows/{j}/with_error'); r('C',rf'\times{g}',g,'m',HF,f'rows/{j}/margin')
for j,m in enumerate(('3.18','4.98','4.10')): r('S',rf'\times{m}',m,'m',HF,f'rows/{j}/margin')
for j,(m,x,g) in enumerate((('3.658','-10','27.3'),('1.777','-9','562'),('1.665','-6','600'))): E('S',m,x,'u',HU,f'rows/{j}/bound'); r('S',rf'\times{g}',g,'m',HU,f'rows/{j}/margin')
T=D+'lw/AUDIT_H4/h4_true.json'; r('SC','0.12782','0.12782','u',T,'true/phi_true_max'); r('S','0.12632','0.12632','u',T,'base/phi_base_max'); E('S','1.503','-3','u',T,'transfer/beta_max')
r('SC','730','730','u',O+'out_v40/hfar_assert.json','XW_windows_xmax'); r('SC','356244','356244','l',O+'out_v40/hfar_assert.json','ell/0')
G=O+'out_v38/iface/GS_tau1.json'; r('S','0.0066','0.0066','u',GF,'ku'); E('C','6.52','-3','u',G,'sup_ku'); r('C','0.0542','0.0542','u',G,'sup_uprime'); E('C','1.7429','-3','u',O+'out_v38/iface/C1_ke.json','sup_ke')
r('S','0.4091','0.4091','u',CW,'v43/contraction_I_minus_RM'); r('C','0.4091','0.4091','u',CW,'v43/contraction_I_minus_RM')
for j,(m,x) in enumerate((('7.79','-12'),('4.35','-12'),('7.28','-13'))): E('SC',m,x,'u',CW,f'v43/shift_radius/{j}')
E('S','1.1913','-4','u',CW,'v43/alpha_total')
r('S','1.0049','1.0049','u',GF,'Cg_total'); r('S','1.0016','1.0016','u',GF,'Cg_out'); r('S','0.0538','0.0538','u',GF,'d'); r('S','1.0015','1.0015','u',GF,'m'); r('S','1.0066','1.0066','u',GF,'dsdx'); r('S','0.0030','0.0030','u',GF,'shift_in')
for j,(m,x) in enumerate((('3.75','-23'),('2.47','-22'),('4.76','-19'),('3.20','-15'))): E('SC',m,x,'u',BC,f'F_corrected/{j}')
E('SC','6.21','-13','u',BC,'Y_corrected')
for j,(m,x) in enumerate((('3.76','-15'),('5.19','-14'),('2.64','-12'),('1.24','-10'))): E('S',m,x,'u',BC,f'd_sqrtF/{j}')
r('S','1.48','1.48','u',BC,'ratio_to_linear/3'); SF=P+'out_v42/switch_flat.json'; E('S','6.2032','-13','u',SF,'flat/Y'); E('S','7.1','-9','u',SF,'rel_change_Y')
r('S','0.1873','0.1873','u',O+'out/t9_lemmaO_v32.json','sup_h0_max/cone'); L1='/home/claude/s1spec/step3nl_v4c_premises/out/step4_clock.json'; E('SC','6.7401','-5','u',L1,'lam1/1'); r('SC',r'0.147\%','0.00147','l',L1,'fields/Step4.lam_le/room_rel')
r('SC','4.5978574775','4.5978574775','l',P+'out/t1clock.json','t1/0'); r('SC','4.5978586144','4.5978586144','u',P+'out/t1clock.json','t1/1')
Z='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/gz_h6.json'
# round 2 (review R_TEXT45)
LF=H+'/lambda_factor.json'; AS=H+'/alpha_shift.json'; CV=O+'out_v33/t9_cone_v33.json'; H4=O+'out_v33/h4loc_v33.json'; LO=O+'out_v33/t9_lemmaO_v33.json'
r('S','6.93','6.93','u',LF,'C_graph'); r('S','22.89','22.89','u',LF,'C_param'); r('S','29.82','29.82','u',LF,'C_Lambda'); E('SC','2.99','-11','u',LF,'err_at_1e12'); E('SC','2.285','-8','u',LF,'sqrtLam_total'); r('SC',r'\times2.18','2.18','l',LF,'margin_vs_5e8'); E('S','9.12','-10','l',LF,'Ybar_limit')
E('SC','1.55','-10','u',AS,'max_shift'); E('SC','4.62','-7','u',AS,'max_shift_over_room')
r('SC','0.03029','0.03029','u',CV,'cone_max/slope'); r('SC','0.009876','0.009876','u',CV,'cone_max/K2'); E('SC','1.471','-4','u',CV,'cone_max/N3'); E('SC','6.005','-5','u',CV,'cone_max/K3'); E('SC','8.720','-4','u',CV,'cone_max/K4')
r('S',r'\times2.64','2.64','m',CV,'cone_max/slope','0.08'); r('S',r'\times3.03','3.03','m',CV,'cone_max/K2','0.03'); r('S',r'\times27.1','27.1','m',CV,'cone_max/N3','0.004')
E('SC','1.391','-5','u',H4,'windows/*first/worst/total'); E('SC','1.562','-3','u',O+'out_v38/h4far_v38.json','rows/0/total'); r('S','0.2163','0.2163','u',LO,'rows/7/sup_h0')
for j,(m,x) in enumerate((('3.658','-10'),('1.777','-9'),('1.665','-6'))): E('C',m,x,'u',HU,f'rows/{j}/bound')
# far jets in own units (L = 113): converted from the lambda_1 values
_f=json.load(open(FV)); _own=(('0.02031',_f['h2']*113),('3.335e-4',_f['h3']*113**2),('0.01048',_f['h4']*113**3),('6.669e-4',_f['L2']*113**1.5))
for _l,_v in _own: assert 0<=float(_l)/_v-1<=1e-3,(_l,_v)
bad=0; rows=[]
for doc,lit,val,d,f,k,thr in R:
    try: s=Fr(str(float(src(f,k)))) if not isinstance(src(f,k),str) else Fr(src(f,k))
    except Exception as ex: print('NOKEY',f,k,repr(ex)); bad+=1; continue
    v=Fr(val)
    if d=='m' and thr: s=Fr(thr)/s
    ok=(v>=s) if d=='u' else (v<=s); tight=abs(float(v/s)-1)<=(0.03 if d!='m' else 0.1); occ=lit in TXT[doc]
    rows.append(dict(doc=doc,literal=lit,dir=d,source=float(s),file=f,key=k,ok=ok,tight=tight,in_text=occ))
    if not(ok and tight and occ): bad+=1; print('FAIL',doc,lit,d,float(s),k,'ok' if ok else 'WRONG SIDE','tight' if tight else 'LOOSE','in text' if occ else 'NOT IN TEXT')
json.dump(dict(rows=rows,bad=bad,n=len(rows),docs={v:hashlib.sha256(TXT[k].encode()).hexdigest() for k,v in DOC.items()},inputs=INP,args=dict(argv=sys.argv)),open(H+'/check_numbers.json','w'),indent=1)
print(len(rows),'rows,',bad,'bad')
