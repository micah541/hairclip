#!/usr/bin/env python3
"""Compare the sha256 pins of <repo>/certificates/MANIFEST_addendum.json with this machine's proof tree
(/home/claude/<path>) -- i.e. were the files pinned on the other machine the ones produced here?  Read-only.
usage: check_addendum_pins.py <MANIFEST_addendum.json>"""
import sys, json, hashlib, os
d = json.load(open(sys.argv[1]))
same = diff = miss = 0
for e in d['pinned_files']:
    p = os.path.join('/home/claude', e['path'])
    if not os.path.isfile(p): miss += 1; print('MISSING locally:', e['path']); continue
    h = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    if h == e['sha256']: same += 1
    else:
        # CRLF-insensitive retry
        b = open(p, 'rb').read()
        h2 = hashlib.sha256(b.replace(b'\n', b'\r\n')).hexdigest()
        tag = 'CRLF-only' if h2 == e['sha256'] else 'DIFFERENT'
        diff += 1; print(tag, e['path'], h[:12], 'vs pinned', e['sha256'][:12])
print(f'{len(d["pinned_files"])} pins: {same} identical, {diff} differ, {miss} not in local tree')
