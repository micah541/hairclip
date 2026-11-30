"""Builds logs/FIELD_TABLE.md: every EIC entry -> where its meaning lives (Num field / interface), kind, file, key, raw, lit, dir."""
import csv, re
EIS = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS/'
rows = list(csv.DictReader(open('/home/claude/s1spec/writeup/lean_wp/WP21S/logs/fields.tsv'), delimiter='\t'))
loc = {}
for f, s in (('NumW', 'NumEIW'), ('NumT', 'NumEIT')):
    txt = open(EIS + f + '.lean').read()
    for m in re.finditer(r'((?:\s+@cert [^\n]*\n)+)\s+(\w+) :', txt):
        for k in re.findall(r'key=("[^"]*"|\S+)', m.group(1)):
            k = k.strip('"').replace('/%2D', '/-')
            loc[k] = f'{s}.{m.group(2)}'
IFACE = dict(lemma='Hyp.ModBounds (via AB, BTx, BTc)', input=None, derived='Hyp.EIArith', a='Hyp.EIArith')
out = ['| # | EIC field | meaning in | kind | file (under /home/claude/s1spec/) | key | raw | lit (eiC) | dir |', '|---|---|---|---|---|---|---|---|---|']
for i, r in enumerate(rows, 1):
    where = loc.get(r['key']) or IFACE.get(r['kind']) or ('Hyp.BeBox' if r['lean_field'] in ('S0V', 'S1V') else 'Hyp.I3p')
    out.append(f"| {i} | `{r['lean_field']}` | `{where}` | {r['kind']} | `{r['file'].replace('/home/claude/s1spec/', '')}` | `{r['key']}` | {r['raw']} | {r['lit']} | {r['dir']} |")
open('/home/claude/s1spec/writeup/lean_wp/WP21S/logs/FIELD_TABLE.md', 'w').write('\n'.join(out) + '\n')
print(len(rows), 'rows;', sum(1 for r in rows if r['key'] in loc), 'with a Num field')
