"""fork M: generate SAD1/PW2Ytil.lean from PW1Ytil.lean (namespace PW2.M, level-2 plateaus: YaL = NumRamp2.q_2_x Y_C literal,
Y1L = d1_tree_L2b w/2/plateau1, Y2L = w/2/plateau_O)."""
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
s = open(H + 'PW1Ytil.lean').read()
s = s.replace('namespace CWFlow.Hairclip.Step3.SA.D1.PW1', 'namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M').replace('end CWFlow.Hairclip.Step3.SA.D1.PW1', 'end CWFlow.Hairclip.Step3.SA.D1.PW2.M')
s = s.replace("'CWFlow.Hairclip.Step3.SA.D1.PW1.", "'CWFlow.Hairclip.Step3.SA.D1.PW2.M.")
s = s.replace('def YaL : ℝ := 87.336484641982', 'def YaL : ℝ := 684.88806856386').replace('def Y1L : ℝ := 107.89867354518', 'def Y1L : ℝ := 858.13333727923').replace('def Y2L : ℝ := 928.450026813', 'def Y2L : ℝ := 8036.3070959966')
i = s.index('/-!'); j = s.index('-/', i) + 2
head = open(H + 'PW2Ytil.lean').read().split('/-!', 1)[1].split('-/', 1)[0]
s = s[:i] + '/-!' + head + '-/' + s[j:]
assert s.count('87.33') == 0 and s.count('928.45') == 0
open(H + 'PW2Ytil.lean', 'w').write(s); print('ok')
