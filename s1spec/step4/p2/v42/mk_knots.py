"""mk_knots.py: B-1 fix data.  Writes out_v42/tip_knots.json (the 41 tip knots xtip of rep.Mesh on the machine that made the pinned store polished_v2, exact hex doubles + sha256)
and v42/rep_knots.py (t1/rep.py with ONE added statement: Mesh.__init__ takes xtip from that file).  t1/rep.py is not edited.
Sources, which must agree bit for bit: (1) t7/fixed_coarse.json, field xtip: written by t7/c2r3.py on Nov 10 on the original machine; (2) the integer fit of the
review R_P2V43 (r8_knots.py, xtip_fit.json).  Also: (JT, XT, h0, cT) is one and the same tuple in all 181 stored slabs and in t7/phi_store.json, so one knot vector serves all meshes."""
import sys, json, hashlib, os, pickle, glob
import numpy as np
S4 = '/home/claude/s1spec/step4'; V = S4 + '/p2/v42'; OV = S4 + '/p2/out_v42'; T = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P2V43/xtip_fit.json'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
A = [float(v).hex() for v in json.load(open(S4 + '/t7/fixed_coarse.json'))['xtip']]; B = json.load(open(T))['xtip']; assert A == B and len(A) == 41
sys.path.insert(0, S4 + '/t1')
from polstore import load_slab
cf = set()
for i in range(181):
    d = pickle.load(open(f'{S4}/t1/polished_v2/slab_{i:03d}.pkl', 'rb')); c = d['cfg']; cf.add((c['JT'], float(c.get('XT', 40.0)), float(c['h0']), float(c['cT'])))
m = json.load(open(S4 + '/t7/phi_store.json'))['mesh']; cf.add((m['JT'], float(m.get('XT', 40.0)), float(m['h0']), float(m['cT']))); assert len(cf) == 1, cf
JT, XT, h0, cT = cf.pop(); here = (h0 / cT) * ((1 + cT * XT / h0) ** (np.arange(JT + 1) / JT) - 1); here[-1] = XT
ulp = [int(round((float.fromhex(a) - float(b)) / np.spacing(b))) if b else 0 for a, b in zip(A, here)]
data = dict(cfg=dict(JT=JT, XT=XT, h0=h0.hex(), cT=cT.hex()), xtip=A)
data['xtip_sha256'] = hashlib.sha256('\n'.join(A).encode()).hexdigest()
out = dict(data, note='xtip_sha256 = sha256 of the 41 hex strings joined by newlines', ulps_from_this_machines_pow=ulp,
           sources={'t7/fixed_coarse.json': sha(S4 + '/t7/fixed_coarse.json'), 'R_P2V43/xtip_fit.json': sha(T)}, slabs_checked=181,
           args=dict(argv=sys.argv, numpy=np.__version__, script=sha(__file__)))
json.dump(out, open(OV + '/tip_knots.json', 'w'), indent=1)
t = open(S4 + '/t1/rep.py').read(); old = "self.xtip[-1] = XT\n"; assert t.count(old) == 1
new = old + "        self.xtip = _stored_xtip(JT, XT, h0, cT)                                   # v42 (B-1): stored knots, not this machine's pow\n"
add = f'''

def _stored_xtip(JT, XT, h0, cT):
    """v42: the tip knots of the pinned store polished_v2 (exact hex doubles, p2/out_v42/tip_knots.json); any other mesh is refused"""
    import json, hashlib, os, sys
    d = json.load(open('{OV}/tip_knots.json')); c = d['cfg']
    assert hashlib.sha256('\\n'.join(d['xtip']).encode()).hexdigest() == d['xtip_sha256'] == '{data['xtip_sha256']}'
    assert (JT, float(XT), float(h0).hex(), float(cT).hex()) == (c['JT'], c['XT'], c['h0'], c['cT']), ('mesh without stored knots', JT, XT, h0, cT)
    if os.path.exists('{V}/mesh_use.log'):                                      # use log (private mount namespace of ns42.py only)
        open('{V}/mesh_use.log', 'a').write(os.environ.get('V42_STAGE', '') + ' ' + ' '.join(sys.argv) + '\\n')
    return np.array([float.fromhex(v) for v in d['xtip']])
'''
i = t.index('\n\nclass Mesh:'); open(V + '/rep_knots.py', 'w').write((t[:i] + add + t[i:]).replace(old, new))
print('cfg', JT, XT, h0, cT, '| ulps vs this machine', {j: u for j, u in enumerate(ulp) if u}, '| sha', data['xtip_sha256'])
