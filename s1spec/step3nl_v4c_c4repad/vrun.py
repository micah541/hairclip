"""usage: unshare -rm python3 -I -B vrun.py <run|pinned> <name> <script.py> [args...]
Private namespace: step3nl_v4c = overlay(real tree + certificate files of run <run>); on top, the verifier's constant files get the LEAN literals of the
shadow tree (each JSON double := smallest double >= literal for dir=up, largest <= literal for dir=down), so the verifier evaluates at constants that
dominate the re-padded Lean literals.  Then runs the script with the production environment of verifier/run_v4c.sh (nice 19, RSS watchdog)."""
import sys, os, json, re, math, subprocess, importlib.util, hashlib
from fractions import Fraction as Fr
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; S1 = '/home/claude/s1spec'; T = S1 + '/step3nl_v4c'
run, name, script = sys.argv[1:4]; args = sys.argv[4:]
up, wk = f'{ROOT}/ov/v_{name}/upper', f'{ROOT}/ov/v_{name}/work'; os.makedirs(up, exist_ok=True); os.makedirs(wk, exist_ok=True)
low = T if run == 'pinned' else f'{ROOT}/ov/{run}/step3nl_v4c/upper:{T}'
subprocess.run(['mount', '-t', 'overlay', 'overlay', '-o', f'lowerdir={low},upperdir={up},workdir={wk},userxattr', T], check=True)
if run != 'pinned':
    sp = importlib.util.spec_from_file_location('nt', '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_plan/tools/numerics_table.py')
    NT = importlib.util.module_from_spec(sp); sys.dont_write_bytecode = True; sp.loader.exec_module(NT)
    VF = ('v4cert/out/constants_v4.json', 'v4bcert/out/e0v4b_constants.json', 'v4bcert/out/e2v4b_constants.json', 'v4bcert/out/strip_cubic_v4c.json', 'v4bcert/out/r2_strip_ibp.json', 'cubic_E0fine_0.001_0.01_0.01.json')
    J = {f: json.load(open(f'{T}/{f}')) for f in VF}; n = 0; ch = []
    def dbl(q, d):
        x = float(q)
        if d == 'up': return x if Fr(x) >= q else math.nextafter(x, math.inf)
        return x if Fr(x) <= q else math.nextafter(x, -math.inf)
    miss = []
    for m in re.finditer(r'^  (\w+) := (\S+)\s+-- (.+) (up|down)\s*$', open(f'{ROOT}/shadow/EIS/Const.lean', encoding='utf-8').read(), re.M):   # eiC: comment = constants_v4 key
        k = m.group(3).strip(); par = J[VF[0]]['constants'].get(k)
        if par is None: miss.append((m.group(1), k)); continue
        v = dbl(Fr(m.group(2)), m.group(4)); n += 1
        if v != par['value']: ch.append((VF[0], k, par['value'], v)); par['value'] = v
    print('eiC fields without a constants_v4 key:', miss)
    for lf in ('E02S/Const.lean', 'Cells/Table.lean'):
        p = f'{ROOT}/shadow/{lf}'
        if not os.path.exists(p): continue
        for ln, body, dtxt, field in NT.scan_lean(p):
            cl, _ = NT.parse_tag(body)
            for c in cl:
                f = next((v for v in VF if c.get('file', '').endswith('/' + v)), None)
                if not f or c.get('dir') not in ('up', 'down') or 'lit' not in c: continue
                L = NT.parse_numtuple(c['lit']); assert len(L) == 1; k = c['key']; v = dbl(L[0], c['dir'])
                k = k.strip('"'); base = J[f] if (f.startswith('cubic') or f.endswith('r2_strip_ibp.json')) else J[f]['constants']
                k0 = re.sub(r'^constants[/.]', '', k); ks = None
                for cand in ([k0], k0.split('/'), k0.split('.'), re.split(r'[/.]', k0)):   # first way of reading the key that lands on a float or a {value: float}
                    q_ = base
                    try:
                        for q in cand: q_ = q_[int(q)] if isinstance(q_, list) else q_[q]
                    except (KeyError, TypeError, ValueError, IndexError): continue
                    ks = cand + (['value'] if isinstance(q_, dict) and 'value' in q_ else []); break
                assert ks is not None, (f, k); par = base
                for q in ks[:-1]: par = par[int(q)] if isinstance(par, list) else par[q]
                if isinstance(par, list): ks[-1] = int(ks[-1])
                if ks[-1] == 'raw' and 'value' in par: ks[-1] = 'value'
                old = par[ks[-1]]; assert isinstance(old, float), (f, k, old); n += 1
                if v != old: ch.append((f, k, old, v)); par[ks[-1]] = v
    for f in VF: open(f'{T}/{f}', 'w').write(json.dumps(J[f], indent=1))
    json.dump(ch, open(f'{ROOT}/ov/v_{name}/constants_changed.json', 'w'), indent=1); print('constants set from Lean literals:', n, 'changed:', len(ch), flush=True)
env = dict(PATH='/usr/bin:/bin', HOME='/tmp', PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', NEW='1', V4B='1', V4C='1', THETA='0.05', ADD='abcd', FIX='1', S0V='0.0153', S1V='0.6', DELTA='0.2', MOD='ibp', MODA='25', ETA='0.01', FLUX0='1.64e-20', FLUX2='8.0e-20', LY1SQ='5e-8', TAG=os.environ.get('TAG', 'fin13v4c'))
os.makedirs(f'{ROOT}/runs/v_{name}', exist_ok=True); os.chdir(f'{ROOT}/runs/v_{name}')
lg = os.path.basename(script) + '_' + '_'.join(a.split('/')[-1] for a in args)
r = subprocess.run(['/usr/bin/nice', '-n', '19', sys.executable, '-I', ROOT + '/tools/watchdog.py', lg + '.log', lg + '.pid', '--', sys.executable, '-B', script] + args, env=env)
print(open(lg + '.log').read()[-1500:]); sys.exit(r.returncode)
