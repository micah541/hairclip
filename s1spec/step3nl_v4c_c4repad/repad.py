"""Builds the shadow Lean tree with the re-padded literals (the real Lean tree is read-only input).
 1. shadow/ := copy of lean/CWFlow/Hairclip/**/*.lean (LF).
 2. every @cert tag outside ModM/{Const,Arith}.lean whose certificate file was recomputed on C^4: the tag is pointed to out/cert/...; if the
    current literal does not cover the C^4 double, new literal := C^4 double padded outward by PAD, rounded outward to 12 significant digits.
 3. unit M: modm/c4/gen_c4.py on the shadow (same keep-or-pad rule); composite right-hand sides eiC/e02C/Table that fail are bumped to need*(1+PAD)
    and the loop restarts; emits ModM/{Const,Arith}.lean into the shadow (Chain, HDefs must be unchanged).
 output: out/changes.json (every changed literal), shadow/, out/repad.log.   env RP_PAD (default 1e-6), RP_RUN (default c4_1)"""
import os, sys, re, json, glob, shutil, subprocess, importlib.util, hashlib
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
ROOT = '/home/claude/s1spec/step3nl_v4c_c4repad'; LEAN = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'; SH = ROOT + '/shadow'
PAD = Fr(os.environ.get('RP_PAD', '1e-6')); CERT = ROOT + '/out/cert'
PADF = json.loads(os.environ.get('RP_PADF', '{}'))        # per-literal overrides {"E02S/Const.lean:ALIN_sq": "1e-9"}
sys.path.insert(0, ROOT + '/modm'); from modm_dsl import dec_round, dec_str
sp = importlib.util.spec_from_file_location('nt', '/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_plan/tools/numerics_table.py')
NT = importlib.util.module_from_spec(sp); sp.loader.exec_module(NT); NT.ROOT = '/home/claude'
shutil.rmtree(SH, ignore_errors=True)
for f in glob.glob(LEAN + '/**/*.lean', recursive=True):
    q = SH + '/' + os.path.relpath(f, LEAN); os.makedirs(os.path.dirname(q), exist_ok=True)
    open(q, 'w', encoding='utf-8', newline='\n').write(open(f, encoding='utf-8', newline='').read().replace('\r\n', '\n'))
log = open(ROOT + '/out/repad.log', 'w')
def say(*a): print(*a); print(*a, file=log)
def certpath(f):
    n = f.replace('/home/claude/', ''); n = n[7:] if n.startswith('s1spec/') else n
    t, r = n.split('/', 1); t = 'step3nl_v4c' if t == 'step3nl_v4' else t
    p = f'{CERT}/{t}/{r}'
    return p if os.path.isfile(p) else None
def newlit(raw, up, pad):
    x = raw + abs(raw) * pad if up else raw - abs(raw) * pad
    return dec_round(x, 12, up)
# composites: fields whose validity in Lean is PROVED from the ingredients by a ModArith fact `ingredients <= field` (not a certificate premise);
# they are kept unless that fact fails (step 3)
COMP = {'EIS/Const.lean': {'BETA0', 'BETA0_dlead', 'BETA1', 'BETAF', 'QB', 'CAB0', 'CAB0_dlead', 'MAB', 'PHIAB', 'QAB'} | {f'SF_{t}_{r}' for t in ('beta', 'ab') for r in ('0', '1', '2', '3', 'al')},
        'E02S/Const.lean': {'H33', 'OFFD', 'LOOPC', 'HOB', 'H12AB', 'H12B', 'FNEED', 'NEEDE', 'PI3T', 'DAB', 'PI3', 'f572'},
        'Cells/Table.lean': {'beta0lead', 'beta0dlead', 'beta1', 'betaF', 'qb', 'strip', 'qblSup'}}
kept = []
def sci(q):      # Lean literal text, plain or scientific
    t = dec_str(q); return t
fldname = lambda f: f.split('.')[-1]
changes = []; retag = 0; problems = []
def setlit(path, field, old, new, why, c4=None, up=True):
    """replace the literal `old` of field/def `field` in file `path` (def-block `field := lit` or `def field : ℚ := lit`)."""
    s = open(path, encoding='utf-8').read()
    pats = [r'(^\s+%s\s*:=\s*)(-?\d+\.?\d*(?:[eE][-+]?\d+)?)(?=\s*(?:--.*)?$)' % re.escape(field), r'(^def %s : ℚ := )([-+0-9.eE]+)(?=\s*$)' % re.escape(field)]
    n = 0
    for p in pats:
        def f(m):
            nonlocal n
            if Fr(m.group(2)) != old: return m.group(0)
            n += 1; return m.group(1) + sci(new)
        s = re.sub(p, f, s, flags=re.M)
    if n == 0 and any(c['field'] == field and c['file'] == os.path.relpath(path, SH) and Fr(c['old']) == old and Fr(c['new']) == new for c in changes): return
    if n != 1: problems.append((path, field, n)); return
    s = re.sub(r'(?<=lit=)(%s)(?= dir=)' % r'[-+0-9.eE]+', lambda m: sci(new) if Fr(m.group(1)) == old else m.group(1), s)
    open(path, 'w', encoding='utf-8', newline='\n').write(s)
    ln = [i for i, l in enumerate(s.split('\n'), 1) if re.match(r'\s*(def )?%s\s*(: ℚ )?:= ' % re.escape(field), l) and sci(new) in l]
    changes.append(dict(file=os.path.relpath(path, SH), field=field, line=ln, old=dec_str(old), new=sci(new), c4=c4, dir='up' if up else 'down', why=why))
for f in sorted(glob.glob(SH + '/**/*.lean', recursive=True)):
    rel = os.path.relpath(f, SH)
    if rel in ('ModM/Const.lean', 'ModM/Arith.lean'): continue
    if '@cert' not in open(f, encoding='utf-8').read(): continue
    todo = []; edits = []
    for lineno, body, dtxt, field in NT.scan_lean(f):
        cl, legacy = NT.parse_tag(body)
        for c in cl:
            if 'file' not in c or 'key' not in c: continue
            p = certpath(c['file'])
            if not p: continue
            try: raws = NT.read_raw(p, c['key'])
            except Exception as e: problems.append((rel, lineno, c['key'], str(e)[:80])); continue
            lits = NT.parse_numtuple(c['lit']) if 'lit' in c else None
            if lits is None or 'dir' not in c: problems.append((rel, lineno, 'legacy tag', c['key'])); continue
            if len(raws) != len(lits): problems.append((rel, lineno, 'arity')); continue
            for L, R in zip(lits, raws):
                lo, hi = NT.ends(R); d = c['dir']; E = hi if d == 'up' else lo
                bad = (L < E) if d == 'up' else (L > E) if d == 'down' else (NT.exact_value(R) != L)
                if bad and fldname(field) in COMP.get('EIS/Const.lean' if rel.startswith('EIS/') else rel, ()): kept.append(dict(file=rel, field=field, lit=dec_str(L), c4=float(E), rel=float((Fr(E) - L) / abs(L)))); continue
                if bad:
                    if d == 'exact': problems.append((rel, lineno, 'EXACT changed', field, str(L), float(E))); continue
                    pd = Fr(PADF.get(f'{rel}:{field}', str(PAD)))
                    todo.append((field, c, L, E, newlit(E, d == 'up', pd), d == 'up'))
            old = re.search(r'file=(\S+) key=', body)
            edits.append((lineno, c['file'], c['key'], c.get('raw'), raws))
    if not edits: continue
    lines = open(f, encoding='utf-8').read().split('\n')
    for ln, fp, key, raw, raws in edits:
        l = lines[ln - 1]; np = 's1spec/step3nl_v4c_c4repad/out/cert/' + os.path.relpath(certpath(fp), CERT)
        if l.count('file=' + fp) >= 1: l = l.replace('file=' + fp, 'file=' + np, 1); retag += 1
        else: problems.append((rel, ln, 'file text not on tag line')); 
        if raw and len(raws) == 1:
            lo, hi = NT.ends(raws[0]); nr = raws[0].text if lo == hi else None
            if nr and ('raw=' + raw) in l: l = l.replace('raw=' + raw, 'raw=' + nr, 1)
            elif nr is None: problems.append((rel, ln, 'interval raw kept', raw))
        lines[ln - 1] = l
    open(f, 'w', encoding='utf-8', newline='\n').write('\n'.join(lines))
    done = set()
    for field, c, L, E, new, up in todo:
        if (field, L) in done: continue
        done.add((field, L)); tgt = f; fld = c.get('def') or field
        cand = [f] + sorted(glob.glob(os.path.dirname(f) + '/*.lean')); hit = None
        for g in cand:
            if re.search(r'(^\s+%s\s*:=\s*|^def %s : ℚ := )' % (re.escape(field), re.escape(field)), open(g, encoding='utf-8').read(), re.M): hit = g; break
        if hit is None: problems.append((rel, field, 'literal not found')); continue
        setlit(hit, field, L, new, 'certified C^4 value above current literal', c4=float(E), up=up)
        if hit != f:      # the lit= text sits in f
            s = open(f, encoding='utf-8').read(); s = re.sub(r'(?<=lit=)([-+0-9.eE]+)(?= dir=)', lambda m: sci(new) if Fr(m.group(1)) == L else m.group(1), s); open(f, 'w', encoding='utf-8', newline='\n').write(s)
say('tags retagged', retag, 'literals changed (non ModM)', len(changes))
FILES = {'CE': 'EIS/Const.lean', 'C2': 'E02S/Const.lean'}
OUT = ROOT + '/modm/c4/out'; shutil.rmtree(OUT, ignore_errors=True); os.makedirs(OUT)
for it in range(60):
    if os.path.exists(OUT + '/bump.json'): os.remove(OUT + '/bump.json')
    r = subprocess.run([sys.executable, '-I', '-B', ROOT + '/modm/c4/gen_c4.py'], env=dict(RP_LEAN=SH, RP_OUT=OUT, RP_OLDCONST=ROOT + '/modm/base_out/Const.lean', RP_PAD=os.environ.get('RP_PADM', str(PAD)), PATH='/usr/bin'), capture_output=True, text=True)
    if r.returncode == 7:
        b = json.load(open(OUT + '/bump.json')); need, have = Fr(b['need']), Fr(b['have']); new = newlit(need, True, PAD); a, fld = b['field'].split('.')
        say('BUMP', b['fact'], b['field'], float(have), '->', float(new))
        if a == 'C': fld = {'stripBR2': 'strip', 'qblSup': 'qblSup', 'stripABR2': 'stripABR2'}[fld]; setlit(SH + '/Cells/Table.lean', fld, have, new, 'ModArith fact ' + b['fact'], c4=float(need))
        else: setlit(SH + '/' + FILES[a], fld, have, new, 'ModArith fact ' + b['fact'], c4=float(need))
        continue
    say(r.stdout[-1500:]); 
    if r.returncode: say(r.stderr[-3000:]); sys.exit(1)
    break
for x in ('Const', 'Arith'): shutil.copyfile(f'{OUT}/{x}.lean', f'{SH}/ModM/{x}.lean')
for x in ('Chain', 'HDefs'): assert open(f'{OUT}/{x}.lean').read() == open(f'{SH}/ModM/{x}.lean').read(), x
mc = json.load(open(OUT + '/changed.json')); s = open(SH + '/ModM/Const.lean', encoding='utf-8').read().split('\n')
for k, v in mc.items(): changes.append(dict(file='ModM/Const.lean', field=k, line=[i for i, l in enumerate(s, 1) if l.startswith(f'  {k} := ')], old=v['old'], new=v['new'], c4=v['c4_raw'], dir=v['dir'], why='certified C^4 value not covered'))
for c in changes: c['rel_change'] = float((Fr(c['new']) - Fr(c['old'])) / abs(Fr(c['old']))) if Fr(c['old']) else None
json.dump(dict(pad=str(PAD), changes=changes, problems=[list(map(str, p)) for p in problems], retagged=retag, composites_kept=kept), open(ROOT + '/out/changes.json', 'w'), indent=1)
say('changed literals', len(changes), 'problems', len(problems)); [say('  problem', p) for p in problems]; say('composites kept', len(kept)); [say('  ', k) for k in kept]
