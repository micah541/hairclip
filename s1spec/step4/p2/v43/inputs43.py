"""inputs43.py: transitive inputs (from the pinned manifests) of the stages giving |alpha|, sqrt Lambda, t1, lambda1, the switch; checks that no file changed by v43 occurs -> out/inputs43.json"""
import json, os
S='/home/claude/s1spec/step4'; P=S+'/p2'; b=lambda m: m['stages'] if isinstance(m,dict) else m
prod={}; real=lambda p: p if os.path.isabs(p) else os.path.normpath(f'{S}/{p}')
for f in ('out/FINAL_manifest.json','out_v41/FINAL_manifest_v41.json'):
    for s in b(json.load(open(f'{P}/{f}'))):
        for o in s['outputs']: prod.setdefault(real(o['path']),[]).append((f.split('/')[0]+': '+s['stage'],[real(i['path']) for i in s['inputs']], bool(s.get('pass_A'))))
chg=set()
for r,_,fs in os.walk(P+'/v43/down/final/res/step4'):
    for f in fs: chg.add(S+'/'+os.path.relpath(os.path.join(r,f),P+'/v43/down/final/res/step4'))
out={}
for t in ('out/t9_h1_clam_s180.json','out/t1clock.json','out/h1slab/summary.json','out/ycomp_final.json','out/out_h1slab','out/h1slab/win_summary.json'):
    t=f'{P}/{t}'; seen={}; todo=[t]
    if t not in prod: print('no producer',t); continue
    while todo:
        x=todo.pop()
        if x in seen: continue
        seen[x]=[s[0] for s in prod.get(x,[])]
        for s in prod.get(x,[]): todo+=s[1]
    hit=sorted(set(seen)&chg); ds=[i for s in prod[t] for i in s[1]]
    out[t]=dict(stages=[s[0] for s in prod[t]],direct_inputs=sorted({os.path.relpath(i,S) for i in ds if '/jets' not in i})[:60],n_transitive=len(seen),changed_inputs=hit)
    print(os.path.relpath(t,S),out[t]['stages'],len(seen),'changed inputs:',hit); print('   ',out[t]['direct_inputs'][:14])
json.dump(out,open(P+'/v43/out/inputs43.json','w'),indent=1)
