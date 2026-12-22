"""out/cert/<tree>/...: the certificate files of run <run> (copied from ov/<run>/<tree>/upper) and out/cert/SHA256SUMS.  usage: mkcert.py <run>"""
import sys, os, shutil, hashlib
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; run = sys.argv[1]; L = []
shutil.rmtree(f'{ROOT}/out/cert', ignore_errors=True)
for t in ('step3nl_v4c',):
    up = f'{ROOT}/ov/{run}/{t}/upper'
    for d, _, fs in sorted(os.walk(up)):
        for f in sorted(fs):
            if not f.endswith('.json') or 'ckpt' in d: continue
            r = os.path.relpath(os.path.join(d, f), up); q = f'{ROOT}/out/cert/{t}/{r}'; os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(os.path.join(d, f), q)
            L.append(hashlib.sha256(open(q, 'rb').read()).hexdigest() + f'  {t}/{r}')
open(f'{ROOT}/out/cert/SHA256SUMS', 'w').write('\n'.join(L) + '\n'); print(len(L), 'files')
