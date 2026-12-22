"""proposed @cert tags (NOT applied) from out/*.json; writes $PREM_OUT/PROPOSED_TAGS.txt and a stub Lean file (tools/stub/Stub.lean) for a trial read by numerics_table.py"""
import sys; sys.path.insert(0, "/home/claude/s1spec/step3nl_v4c_premises")
from common import *
D = os.environ.get('PREM_OUT', f'{HERE}/out'); J = {n: json.load(open(f'{D}/{n}.json')) for n in ('s1_arms', 'step4_clock', 'misc_checks')}
# (json, field, Lean file, declaration, literal text in Lean, note)
T = [('s1_arms', a, b, c, d, e) for a, b, c, d, e in [
 ('TipEncl.lo', 'SAD1/ChartTrue.lean', 'def tipLo; also SAD1/TipCert.lean tipLoS1 (replaces README tag)', '2.2490776505754', 'the def is a quotient of integers; TipCert has the decimal'),
 ('TipEncl.hi', 'SAD1/ChartTrue.lean', 'def tipHi; also SAD1/TipCert.lean tipHiS1 (replaces README tag)', '2.2490776515195', 'same'),
 ('TT.lo', 'SAD1/TipCert.lean', 'def ttLo (replaces s1chart.py tag)', '10.2490776505754', ''), ('TT.hi', 'SAD1/TipCert.lean', 'def ttHi (replaces s1chart.py tag)', '10.2490776515195', ''),
 ('TipS.turning_ge', 'M1Tip.lean', 'TipS.turning_ge', '3.4321', ''), ('TipS.X0_le', 'M1Tip.lean', 'TipS.X0_le', '10.2491', ''), ('TipS.X0_nonneg', 'M1Tip.lean', 'TipS.X0_nonneg', '0', ''),
 ('TipS.k0_ge', 'M1Tip.lean', 'TipS.k0_ge; also Numerics.lean:61 (replaces README tag)', '1.5398', ''), ('TipS.D_le', 'M1Tip.lean', 'TipS.D_le; also Numerics.lean:64 (replaces README tag)', '2.5009', ''),
 ('ArmEndS.rayY', 'Glue/RegOpenField.lean', 'def ArmEndS', '57', ''), ('ArmEndS.rayH', 'Glue/RegOpenField.lean', 'def ArmEndS', '0.1', 'Lean text 1 / 10'),
 ('ArmRampS.rayY_Gamma', 'Glue/RegOpenField.lean', 'def ArmRampS', '13.25', ''), ('ArmRampS.rayY_T', 'Glue/RegOpenField.lean', 'def ArmRampS', '0.99', ''), ('ArmRampS.rayH_T', 'Glue/RegOpenField.lean', 'def ArmRampS', '0.1', ''),
 ('ArmCoreS.k', 'Glue/TipRayCompare.lean', 'def ArmCoreS', '1e-6', ''), ('ArmCoreS.dk', 'Glue/TipRayCompare.lean', 'def ArmCoreS', '1e-6', ''),
 ('ArmCoreS.rayH_T', 'Glue/TipRayCompare.lean', 'def ArmCoreS', '1e-6', ''), ('ArmCoreS.pos', 'Glue/TipRayCompare.lean', 'def ArmCoreS', '1e-3', ''),
 ('GS2Cells', 'Glue/GS2Boot.lean', 'def GS2Cells', '5.40e-4', '')] +
 [(f'GS2Sups.{z}.{n}', 'Glue/GS2Boot.lean', 'def GS2Sups', l, '') for z, n, l in (('A', 'k', '5e-3'), ('A', 'psi3', '140'), ('A', 'h2', '430'), ('B', 'k', '1e-4'), ('B', 'psi3', '2400'), ('B', 'h2', '32100'), ('C', 'dpsi3', '83.4'), ('C', 'dh2', '1700'))] +
 [(f'NumModFF.{n}', 'ModM/FFields.lean', f'NumModFF.{n}', '1 - AGL', 'exact comparison is in the script; a tag needs the number 1 - AGL (lit below), which is not in the declaration text') for n in ('agC', 'agS')]]
T += [('step4_clock', 'Step4.lam_le', 'Main/Statement.lean', 'def Step4HandOff (P1.lam); also Numerics.lean:40 (replaces exp(lnlam.1) key)', '6.75e-5', 'kind=d'), ('step4_clock', 'Step4.t1_pos', 'Main/Statement.lean', 'def Step4HandOff (0 < P1.t)', '0', 'kind=d')]
T += [('misc_checks', 'Cells.lamtAbs', 'Cells/Table.lean', 'def lamtAbs (replaces constants.py tag)', '2.561532e-1', '')]
N = open(f'{LEAN}/LemmaU/NumUHair.lean', encoding='utf-8').read(); E = open(f'{LEAN}/EIS/Const.lean', encoding='utf-8').read()
for k in J['misc_checks']['fields']:
    if k.startswith('LaunchLink.'): n = k[11:]; T.append(('misc_checks', k, 'LemmaU/NumUHair.lean', f'NumUHair.{n} (optional: direct cover)', re.search(r'\b%s : Q\.%s ≤ ([\d.e+-]+)' % (n, n), N)[1], ''))
    if k.startswith('NumEIT.'): n = k.split('.')[2]; T.append(('misc_checks', k, 'EIS/NumT.lean', f'NumEIT.{k.split(".")[1]} (optional: explicit majorant)', re.search(r'\n\s*%s := ([\d.e+-]+)' % n, E)[1], ''))
o = ['Proposed @cert tags, NOT applied.  One line per tag; paths relative to /home/claude.  Ordered: certificate field | Lean file | declaration | note.', '']; st = ['namespace Stub']
for j, f, lf, dc, lit, note in T:
    r = J[j]['fields'][f]; kd = 'd' if j == 'step4_clock' else 'c'; L = r['lit'] if 'AGL' in lit else lit
    if 'AGL' in lit: q = Fr(1) - Fr('0.983055791092600994574013384408317506313323974609375'); assert q == Fr(L); L = str(float(q)); assert Fr(L) >= Fr(r['raw'])
    else: assert Fr(lit) == Fr(r['lit']), (f, lit, r['lit'])
    tag = f"@cert file=s1spec/step3nl_v4c_premises/out/{j}.json key=fields/{f}/raw raw={r['raw']!r} lit={L} dir={r['dir']} kind={kd}"
    o += [f'{f} | {lf} | {dc}' + (f' | {note}' if note else ''), '  ' + tag]; i = len(st); st += [f'/-- stub\n{tag} -/', f'def s{i} : ℝ := {L}']
open(f'{D}/PROPOSED_TAGS.txt', 'w').write('\n'.join(o) + '\n'); os.makedirs(f'{D}/stub', exist_ok=True); open(f'{D}/stub/Stub.lean', 'w').write('\n'.join(st) + '\nend Stub\n'); print('tags', len(T))
