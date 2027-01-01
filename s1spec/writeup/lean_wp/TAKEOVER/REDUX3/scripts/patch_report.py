import re
p='REDUX2/REPORT.md'; s=open(p,encoding='utf-8').read()
s=s.replace('Result: @COV@','Result there: all clauses have a PASS row, but this table matched only field names (review F-3).\nIt is replaced by `REDUX3/scripts/coverage_FJ.py` -> `REDUX3/out/coverage_FJ.{json,tsv}`, which also compares each row with the exported Lean clause; result in section 7.')
ctrl='''The outputs `*_neg*.json` hold the controls. Summary (rows that still pass at the reduced literal are true there: the certified lower end `own_lo` of the supremum, or the recorded room, is below it):

| group | factor | result |
|---|---|---|
| ThetaPiv, CellsCertN, quot, sliver (c up to 44), cf table, tame, ST tails, cprime, kernel rows, I_int, Feps2_0..2, tame60, sweeps | own factor in the file | every row meant to fail fails |
| ramp_chi cells | separate cuts of the sups and of the sums | every row fails in one of the two runs |
| Nl0Num lin, sl, mc, gq, sm, sg | 1/10 .. 1/2000 | all undecided or failed; at 97/100 the majorants still pass (they have room) |
| alin, cdr, mstrip, c3s | 1/10, 1/20 | all undecided except C3S_210, whose true value is far below the literal |
| hd_A0, hd_B0, hd_EA1 | 1/100 | all undecided; at 1/2 only hd_EA1 |
| AlphaNum | per family | the family's sum row fails; the other addends pass, as they are unchanged |
| GabNum | literals 100 (too coarse) | the three sups pass, the 2x2 inequality fails as wanted; with 98/100 of the stored literals the lower ends already exceed them |
| dprof, drift, strip, shell, gs2, eiw, zone | 0.999 or 1e-5 | fail; wnorm passes at 0.999 and fails at 1e-5; strip RW passes: its certified enclosure shows a large true room |
| square rows | l/2 | 11 fail, the two sums of hd_EA1 pass (room 0.17) |

An undecided control shows only that the program does not claim the false statement.'''
s=s.replace('@CTRL@',ctrl)
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
rep('| CellsCertN | REDUX/scripts/rdx_cells.py | PASS (earlier) |','''| CellsCertN, HJWCertN | proved in Lean (Redux3/Quad) from the data of REDUX3/scripts/leafgen.py; rdx_cells.py and cells.py are only a second check | theorem |
| hd_A0, hd_B0, hd_EA1 (F-1) | REDUX3/scripts/envl26.py | 6 rows PASS |
| AlphaNum.tame on [0,60] (F-2) | REDUX3/scripts/tame60.py | PASS, 1.5444e-3 < 1 |
| NumEITS, FluxShellNumS (square form) | REDUX3/scripts/sqrows.py | 13 rows PASS, rooms 0.13 to 0.20 of l^2 |
| SW_inn, SW_E, SW_X, SW_rs in ball arithmetic | REDUX3/scripts/sweepb.py | 4 x 2817 entries PASS; smallest relative rooms 2.3e-3, 2.7e-3, 1.2e-4, 9.6e-3 |
| I_int, Feps2_0..2, q_2_2 from the Lean expression | REDUX3/scripts/nd1x.py | PASS; I_int 25360.14329790411 against 25360.143297905 |''')
rep('| hHJW; hCells | S1FINE/out/cells.json; REDUX/out/rdx_cells_run2.json |','| hHJW; hCells | none needed for finiteFK (for finiteFI/FJ: S1FINE/out/cells.json; REDUX/out/rdx_cells_run2.json) |')
rep('REDUX2/out/eit2_envl.json; acell_','REDUX3/out/envl26.json, tame60.json, sqrows.json; REDUX2/out/acell_')
rep('## 2. Changed premises (all others','Continuation in `Redux3/`: `hairclip_blowup_finiteFJ` (two premises in square form) and `hairclip_blowup_finiteFK` (moreover without `hHJW` and `hCells`), see section 8.\n\n## 2. Changed premises (all others')
i=s.index('## 5. What is still done by hand')
s=s[:i]+open('REDUX3/scripts/sec5.md',encoding='utf-8').read()+open('REDUX3/scripts/sec7.md',encoding='utf-8').read()
open(p,'w',encoding='utf-8',newline='\n').write(s)
