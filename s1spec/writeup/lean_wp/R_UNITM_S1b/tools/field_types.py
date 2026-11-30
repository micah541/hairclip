"""RM1b: do Ge_fields_of_FF / Gf_fields_of_FF state exactly the NumMod field types (token-identical after whitespace
normalisation)?"""
import re, sys
S = '/home/claude/s1spec/writeup/lean_wp/UNITM_S1b/snap/'
st = open(S + 'Statement.lean', encoding='utf-8').read(); ff = open(S + 'FFDerive.lean', encoding='utf-8').read()
norm = lambda s: re.sub(r'\s+', ' ', s).strip()
def field(name):
    m = re.search(r'\n  ' + name + r' : (.*?)(?=\n  (?:/--|[A-Z]\w+ :)|\n\n)', st, re.S)
    return norm(m.group(1))
def thm(name):
    m = re.search(r'theorem ' + name + r' :\n(.*?):=\n', ff, re.S)
    body = norm(m.group(1))
    parts = [p.strip() for p in body.split(') ∧ (')]
    parts[0] = parts[0][1:]; parts[-1] = parts[-1][:-1]
    return parts
ok = True
for t, names in (('Ge_fields_of_FF', ['EA0', 'EA1', 'EA2', 'EB0', 'EB1', 'EB2']), ('Gf_fields_of_FF', ['SU0', 'SU1', 'SU2'])):
    ps = thm(t); assert len(ps) == len(names), (t, len(ps))
    for p, n in zip(ps, names):
        same = norm(p) == field(n); ok &= same
        print(t, n, 'IDENTICAL' if same else 'DIFFERENT')
        if not same: print('  thm  :', p); print('  field:', field(n))
print('all identical:', ok)
