"""rerun42.py PHASE [AMP] [TAG]: reruns with the stored tip knots, scripts unmodified, in the private overlay of ns42.py (outputs in the scratch overlay, then copied by finish42.py).
 cloud : closed-manifest stages that load the store and were made on the original machine (switch, clam, t9_lemmaO x2, axis crossing): must reproduce the pins
 h1    : closed stage 4, H1 exact points (long)
 pin   : every stage of manifest v41 that loads the store on this machine (h2f balls, M9 balls, Lemma O x2, GS_tau1) and every stage depending on their outputs, pinned amplification
 v43   : p2/v43/run43.sh (terms off and full; output into the overlay copy of v43/out)
 final : as pin, with the amplification AMP of phase v43, plus the closed-manifest stages that depend on it (the down43.py list)
 dry   : prints the stage list of `final`"""
import sys, re; sys.path.insert(0, '/home/claude/s1spec/step4/p2/v42')
from ns42 import *
PH = sys.argv[1]; dry = PH == 'dry'
M, V38, V39, M41 = (json.load(open(f'{P2}/{f}')) for f in ('out/FINAL_manifest.json', 'out_v38/FINAL_manifest_v38.json', 'out_v39/FINAL_manifest_v39.json', 'out_v41/FINAL_manifest_v41.json'))
AMP = P2 + '/t8se/constants/amp_A1_w180.json'; LW = DIRS['lw']; LOAD = {1, 7, 12, 17, 23}
if not dry: n = NS(sys.argv[3] if len(sys.argv) > 3 else sys.argv[2] if PH in ('v43', 'pin') and len(sys.argv) > 2 else PH)
if PH in ('cloud', 'h1'):
    for i in ((2, 6, 23, 29, 31) if PH == 'cloud' else (4,)):
        s = M['stages'][i]; e = dict(s['env']);  e.update({'H1JOBS': '1'} if i == 4 else {}); n.go(f"v32#{i} {s['stage']}", s['cmd'], f"{S4}/{s['cwd']}", e)
elif PH == 'v43':
    n.go('v43 run43.sh', ['bash', './run43.sh', n.scr + '/r1'], P2 + '/v43')
else:
    ORIG = {f: open(f'{P2}/{f}').read() for f in ('out/FINAL_manifest.json', 'out_v38/FINAL_manifest_v38.json', 'out_v39/FINAL_manifest_v39.json')}
    def refresh():                                                              # scripts that assert input hashes against a manifest: hashes updated in the overlay only
        rep = {}
        for mm in (M, M41, V38, V39):
            for q in mm['stages']:
                for o in q['outputs']:
                    p = real(o['path'])
                    if p in dirty and os.path.exists(p) and sha(p) != o['sha256']: rep[o['sha256']] = sha(p)
        for f, t in ORIG.items():
            for a, b in rep.items(): t = t.replace(a, b)
            open(f'{P2}/{f}', 'w').write(t)
    dirty = set(); skip = ('T8 ', 'camp ')
    if PH in ('final', 'dry'):
        dirty = {AMP}
        if not dry:
            assert os.path.isfile(sys.argv[2]); shutil.copyfile(sys.argv[2], AMP)
            st = [s for s in M['stages'] if s['stage'].startswith('t9.py') and s['pass_A']][0]; n.go('t9 [A]', st['cmd'], f"{S4}/{st['cwd']}", st['env'])
            c = [s for s in M['stages'] if s['stage'].startswith('camp --n3 n3_b1 --window') and not s['pass_A']][0]
            cmd = list(c['cmd']); i = [j for j, x in enumerate(cmd) if x.endswith('camp.py')][0]; cmd[i] = P2 + '/v43/camp43.py'; n.go('camp43 (final)', cmd, f"{S4}/{c['cwd']}", c['env'])
    for m, man in ((('v32', M),) if PH != 'pin' else ()) + (('v41', M41),):
        for i, s in enumerate(man['stages']):
            nm = f"{m}#{i} {s['stage']}"; ins = {real(x['path']) for x in s['inputs']}
            if m == 'v32' and (s['pass_A'] or s['stage'].startswith(skip)): continue
            if not (ins & dirty) and not (m == 'v41' and i in LOAD) and not (dirty and AMP in dirty and 'amp_A1_w180' in json.dumps(s['cmd'])): continue
            outs = [real(o['path']) for o in s['outputs']]
            if dry: print(nm[:110], [os.path.relpath(x, S4) for x in ins & dirty][:4]); dirty |= set(outs); continue
            if s['stage'].startswith('audit_h4'): dirty |= set(outs) | {LW + '/AUDIT_H4/h4_true.json'}; refresh(); n.go('audit_h4 (h4_true.py; manifest hashes updated in the overlay)', ['python3', '-I', '-B', 'h4_true.py'], LW + '/AUDIT_H4'); continue
            if s['stage'].startswith(('tk_', 'v4c_')):
                print('   (repro-harness stage, run directly below or not needed):', nm[:100]); dirty |= set(outs); continue
            if m == 'v41' and i in (1, 12):                                      # resumable stages: they skip balls whose output exists (hashes of script and ball only), so remove the outputs in the overlay
                for o in outs:
                    if re.search(r'/win_(arb_(v32|wide)_)?\d+\.json$', o): os.remove(o)
            dirty |= set(outs); refresh(); hf = s['stage'].startswith('hfar')
            n.go(nm, [f'{S4}/{x}' if hf and x.startswith('p2/') else x for x in s['cmd']], f"{S4}/{s['cwd']}", s['env'])
    if not dry:
        refresh(); GZ = LW + '/TAKEOVER/GZ_H6'; t = open(GZ + '/gz_h6.py').read(); MS = re.search(r"MAN_SHA\s*=\s*'([0-9a-f]+)'", t).group(1)
        open(GZ + '/gz_h6.py', 'w').write(t.replace("LEAN = '/mnt/c/Users/micahw/hairclip/lean", f"LEAN = '{SC}/lean8043/lean").replace(MS, sha(P2 + '/out_v39/FINAL_manifest_v39.json')[:len(MS)]))
        n.go('GZ_H6 (gz_h6.py; manifest hash updated in the overlay)', ['python3', '-I', '-B', 'gz_h6.py', 'out'], GZ)
        T = '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/C1_AUDIT/checks'; o = V + '/c1'; os.makedirs(o, exist_ok=True)
        for c in ('se_switch', 'cone_ray'): shutil.copyfile(f'{T}/{c}.py', f'{o}/{c}.py'); n.go(f'C1_AUDIT {c}.py', ['python3', '-I', '-B', f'{c}.py', f'{o}/{c}.json'], o)
        [open(f'{P2}/{f}', 'w').write(x) for f, x in ORIG.items()]              # step4_clock checks the original manifest hashes; none of its inputs changes
        n.go('step3nl_v4c_premises step4_clock.py', ['python3', '-I', '-B', 'step4_clock.py'], DIRS['prem'])
if not dry: n.collect()
