import json
t=json.load(open('/home/claude/s1spec/writeup/lean_wp/TAKEOVER/GZ_H6/out/LITERAL_TABLE.json'))
L=t['literals']
names={'AX_300':'AX300','AX_490':'AX490','AX_640':'AX640','AX_700':'AX700','AX_cone':'AXcone','D1_1':'D1w1','D1_2':'D1w2',
'F0s':'F0s','S0':'S0s','S1':'S1s','U1_225':'U225','U1_253':'U253','cone_K2':'coneK2Lit','cone_K3':'coneK3Lit','cone_slope':'coneSlopeLit',
'far_K2':'farK2Lit','far_K3':'farK3Lit','far_slope':'farSlopeLit','kS':'kSLit','k_cov':'kCovLit','kf_cov':'kfCovLit','nS':'nSLit','sS':'sSLit','s_cov':'sCovLit','wminExt':'wminExt'}
out=[]
for k in sorted(L):
    v=L[k]; n=names[k]
    out.append(f"/-- {v['meaning']} (`{k}`; Lean target: {v['lean_target']}).\n{v['cert_tag']} -/\ndef {n} : ℝ := {v['lit']}\n")
open('lit_defs.txt','w').write('\n'.join(out))
print(t['sha256'], t['source'])
