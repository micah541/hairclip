"""Render the row table of a gate JSON as Markdown (appendix of GATE_REPORT.md)."""
import json, sys
d = json.load(open(sys.argv[1]))
print('| id | status | basis | own enclosure (upper) | literal | room | source / reason |')
print('|---|---|---|---|---|---|---|')
for r in d['rows']:
    up = '%.10g' % r['upper'] if 'upper' in r else ''
    room = '%.7f' % r['room'] if r.get('room') is not None else ''
    why = (r.get('source', '') + ('; ' + r['reason'] if r.get('reason') else '')).replace('|', '/')
    print('| %s | %s | %s | %s | %s | %s | %s |' % (r['id'], r['status'], r.get('basis', 'own'), up, r.get('literal', ''), room, why[:160]))
