"""Closing check for the late phase, addition to P2CERT/scripts/check.py (which stays as it is).   usage: check2.py   (writes ../out/check2.json)
 1 every constant of L/P2A/BaseCert.lean (leanconst.py) = the one recorded in the outputs that use it;  thresholds re-tested;
 2 scope: outputs of the current box / outputs of the OLD box (N4 = 3e-6, 1.5e-6; nothing current reads their bounds);
 3 sha256 of the Lean files that carry the statement and of all scripts;
 4 outputs older than their script: each must be explained in STALE (with a test);
 5 c4n / the: double run, negatives rejected, 179 slabs;  thin items."""
import json, hashlib, os, glob, difflib, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Q
import leanconst as LC
H = os.path.dirname(os.path.abspath(__file__)); W = os.path.normpath(os.path.join(H, '..')) + '/'; P = os.path.normpath(os.path.join(H, '../../P2CERT')) + '/'; O = P + 'out/'; L = LC.L
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest(); J = lambda p: json.load(open(p)); JL = lambda p: [json.loads(l) for l in open(p)]; bad = []; info = {}
def req(nm, c):
    if not c: bad.append(nm)
C = LC.C; q = lambda s: Q(str(s))
# 1 constants
MAP = dict(nA0=('box', 'A0'), nA4=('box', 'A4'), nW=('box', 'W'), nde=('box', 'de'), nα=('const', 'alpha'), nβ=('const', 'beta'), nΦ=('const', 'Phi'), nCc=('const', 'Cc'), nΦ4=('const', 'Phi4'), nY0=('const', 'nY0'), nD0=('const', 'nD0'), nD4=('const', 'nD4'))
new = J(W + 'out/c4n.json'); old = J(O + 'c4l.json')
for k, (a, b) in MAP.items():
    for nm, d in (('c4n', new), ('c4l', old)): req(f'const {nm} {k}', q(d[a][b]) == C[k])
for nm, d in (('c4n', new), ('c4l', old)): req(f'const {nm} Kp', q(d['const']['Kp']) == LC.Kp)
cy, tp, c5, c7 = J(O + 'c6cyl.json'), J(O + 'c6tip.json'), J(O + 'c5.json'), J(O + 'c7_run1.json')
req('nF', [q(x) for x in cy['nF_exact']] == LC.nF and all(q(x) >= y for x, y in zip(cy['n'], LC.nF))); req('XB', q(cy['XB']) == LC.XB); req('XmF', q(cy['Xm']) == C['XmF'])
req('clock', q(c5['need_I']) == LC.clock and q(c5['start_value_sum']) <= LC.clock); req('lamLow', q(c5['need_lam']) == Q('6.4e-5') and '6.4e-5 ≤ blam D i τ' in LC.TXT); req('rate', q(c5['need_c']) == Q('1e-19') and 'blam D i τ| ≤ 1e-19' in LC.TXT)
req('start', q(c7['N0']) <= Q('1e-14') and q(c7['N4']) <= Q('1e-8') and 'c + b ≤ 1e-14' in LC.TXT and 'c + b ≤ 1e-8' in LC.TXT and q(c7['rel_l']) <= C['nW'])
src = open(P + 'scripts/common.py').read() + open(P + 'scripts/c1.py').read(); grid = [l for l in src.split('\n') if l.startswith('TCA')]
info['TCA_line'] = grid
# 2 scope
CUR = ['c0.json', 'c1_run1.jsonl', 'c1x_run1.jsonl', 'c1k.json', 'c1j_run1.jsonl', 'c3_run1.jsonl', 'c5.json', 'c7_run1.json', 'c6tip.json', 'c6ray.json', 'c6cyl.json', 'w4.json', 'c1w.json', 'link.jsonl', 'c4l.json']
OLD = {f: dict(N0=J(O + f)['N0'], N4=J(O + f)['N4']) for f in ('c4_boot.json', 'c4_final.json')}; OLD['c4a.json'] = 'Arith0 with the numbers of c4_boot; superseded by the per-slab test in c4l/c4n (which import only its functions `search`, `check`)'
for f in ('c4_boot.json', 'c4_final.json'): req('old box is old ' + f, q(OLD[f]['N4']) > C['nA4'])
c4lsrc = open(P + 'scripts/c4l.py', encoding='utf-8').read(); req('c4l reads no old-box output', all(x not in c4lsrc for x in ("'c4_boot.json'", "'c4_final.json'", "'c4a.json'")))
# 3 hashes
lean = {f: sha(L + f) for f in ('P2A/BaseCert.lean', 'P2/Arith4.lean', 'P2/Boot.lean', 'P2/BootAt.lean', 'P2/Fixed0.lean', 'P2/Slab0.lean', 'P2/Joint.lean', 'P2/Sup.lean', 'P2/Slab4.lean', 'P2K/Base.lean', 'P2K/Spline.lean', 'P2K/Weight.lean', 'P2T/Cert.lean', 'P2T/Frame.lean', 'P2T/Link.lean', 'P2T/Cyl.lean', 'P2A/Assembly.lean', 'P2W/Pw.lean', 'P2W/Major.lean', 'P2W/CertN.lean', 'P2W/Main.lean')}
scr = {os.path.relpath(p, os.path.join(P, '..')): sha(p) for p in sorted(glob.glob(P + 'scripts/*.py') + glob.glob(W + 'scripts/*.py'))}
# 4 stale outputs
DEP = {'c0.json': 'c0', 'c1_run1.jsonl': 'c1', 'c1x_run1.jsonl': 'c1x', 'c1k.json': 'c1k', 'c1j_run1.jsonl': 'c1j', 'c3_run1.jsonl': 'c3', 'c5.json': 'c5', 'c7_run1.json': 'c7', 'c6tip.json': 'c6tip', 'c6ray.json': 'c6ray', 'c6cyl.json': 'c6cyl', 'w4.json': 'w4', 'c1w.json': 'c1w', 'link.jsonl': 'lean_link', 'c4l.json': 'c4l', 'c4_boot.json': 'c4', 'c4_final.json': 'c4', 'c4a.json': 'c4a'}
LIBS = {'c1': ['common', 'quad'], 'c6tip': ['common', 'quad', 'c6base', 'c6err'], 'c6ray': ['common', 'quad', 'c6base', 'c6err'], 'c6cyl': ['common', 'quad', 'c6base', 'c6err'], 'lean_link': ['leaneval'], 'c4l': ['common', 'quad', 'c4a']}
mt = os.path.getmtime; stale = {}
for f, s in DEP.items():
    late = [x for x in [s] + LIBS.get(s, ['common', 'quad']) if mt(P + f'scripts/{x}.py') > mt(O + f)]
    if late: stale[f] = late
GUARD = {'c0.json': 'c0.json', 'c1_run1.jsonl': 'c1.jsonl', 'c1j_run1.jsonl': 'c1j.jsonl', 'c3_run1.jsonl': 'c3.jsonl', 'c5.json': 'c5.json', 'c7_run1.json': 'c7.json', 'c1w.json': 'c1w.json', 'c4_boot.json': 'c4_boot.json', 'c4_final.json': 'c4_final.json', 'c4a.json': 'c4a.json', 'c6tip.json': 'c6tip.json'}
why = {}
def later_run(f, late):
    """a rerun (out/guard*) that is younger than the changed files and byte-identical"""
    for g in ('re', 'guard2/', 'guard/'):
        p = W + 'out/re/' + GUARD.get(f, '-') if g == 're' else O + g + GUARD.get(f, '-')
        if os.path.exists(p) and sha(p) == sha(O + f):
            rest = [x for x in late if mt(P + f'scripts/{x}.py') > mt(p)]
            if not rest: return f'byte-identical rerun {os.path.relpath(p, os.path.join(P, ".."))} is younger than the scripts'
            if rest == ['c1']: return c1_why(g)
def c1_why(g):
    """c1.py was edited after its last full run: the edit is exactly these lines; `rng` (line 26) refuses non-finite centres before, so `fin(v)` cannot fire where it did not, and `not ok` implies v = a centre"""
    r = W + 'out/c1_part.jsonl'
    if not os.path.exists(r): return None
    A = {d['slab']: d for d in JL(O + 'c1_run1.jsonl')}; B = JL(r)
    s = open(P + 'scripts/c1.py').read(); ok = s.count('                fin(v)\n                if v > -1e299 or not ok: rec(\'lk\', ok, v)\n') == 1 and s.count('return fin(L[0]), fin(s.upper())') == 1
    return f'edit after the last full run (out/{g}c1.jsonl) = 2 lines at `lk` that can only refuse; current file rerun on slabs {[d["slab"] for d in B]}: rows identical' if ok and len(B) >= 3 and mt(r) > mt(P + 'scripts/c1.py') and all(A[d['slab']] == d for d in B) else None
for f, late in stale.items():
    w = later_run(f, late); why[f] = dict(newer=late, explanation=w)
    if w is None: bad.append(('stale without explanation', f, late))
# 5 new outputs
req('c4n double', sha(W + 'out/c4n.json') == sha(W + 'out/c4n_run2.json')); req('the double', sha(W + 'out/the.json') == sha(W + 'out/the_run2.json'))
req('c4n all', new['all'] is True and new['slabs'] == 179 and [r['slab'] for r in new['rows']] == list(range(2, 181)) and all(all(r['ok'].values()) for r in new['rows'])); req('the all', J(W + 'out/the.json')['all'] is True)
for f in ('c4n_negA4.json', 'c4n_negslk.json', 'the_neg.json'): req('negative passes ' + f, J(W + 'out/' + f)['all'] is False)
rm = new['smallest_room']; G = lambda i, k: next(r for r in new['rows'] if r['slab'] == i)['G'][k]
thin = dict(hC=rm['hC'], hPhi=rm['hPhi'] + ['set by the optimiser (constraint 0.98 PHI4), not a measured room'], Arith0={k: rm[k] for k in ('P', 'Q', 'Phi')}, hD='set by the optimiser (constraint cd <= 0.9995)', Y0_le_nY0='%.7f' % (float(C['nY0']) / float(new['closing']['Y0_lean'])), finLam='%.12f' % (float(C['lmaxF']) / (float(tp['lmax']) if False else float(q(c5['lam_min'])))), the='%.3g' % (float(C['nde']) / float(new['basecert_extra']['the_sup_bd'])), slack=['%.3f' % (b / max(float(r['slack'][j]) for r in new['rows'])) for j, b in enumerate((.0022, 5, 14000))])
o = dict(ok=not bad, bad=bad, constants={k: str(v) for k, v in C.items()}, nF=[str(v) for v in LC.nF], current=CUR + ['WITN/c4n.json', 'WITN/the.json'], old_box=OLD, stale=why, thin=thin, info=info, lean=lean, scripts=scr, outputs={**{f: sha(O + f) for f in CUR}, **{'WITN/' + os.path.basename(p): sha(p) for p in sorted(glob.glob(W + 'out/*.json*')) if not p.endswith('check2.json')}}, not_covered=['pins (manifest)', 'the premise P1X.P1Cert', 'RayCert clause j = 3 is the amended one (as in Lean)'])
json.dump(o, open(W + 'out/check2.json', 'w'), indent=0); print('ok', not bad, bad); print(json.dumps(thin)); print(json.dumps(why, indent=0))
