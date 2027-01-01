"""writes REDUX3/COMMIT_FILES.txt (paths relative to the repository, LF)"""
import os; R='/mnt/c/Users/micahw/hairclip/'; T='s1spec/writeup/lean_wp/TAKEOVER/'; L='lean/CWFlow/Hairclip/'; o=[]; x=[]
for d in (L+'Redux2',L+'Redux3',T+'REDUX2',T+'REDUX3'):
    for p,ds,fs in os.walk(R+d):
        for f in fs:
            q=os.path.relpath(os.path.join(p,f),R); e=f.rsplit('.',1)[-1]; sz=os.path.getsize(R+q)
            bad=e in ('pkl','npz','tmp','pid','pyc','olean','ilean') or '_pre_' in f or '/tmp/' in q or '/__pycache__/' in q or q.startswith(T+'REDUX2/snap/') or (e in('log','txt') and sz>1e6) or f.endswith(('.z','.gz')) or f.startswith('NegTest.lean') and q.startswith(L)
            (x if bad else o).append(q)
o.append(T+'REDUX3/COMMIT_FILES.txt'); o=sorted(set(o)); open(R+T+'REDUX3/COMMIT_FILES.txt','w',newline='\n').write('\n'.join(o)+'\n'); print(len(o),'files',sum(os.path.getsize(R+q) for q in o if os.path.exists(R+q)),'bytes; excluded',len(x)); print('\n'.join(x))
