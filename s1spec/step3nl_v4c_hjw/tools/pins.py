"""collect sha256 pins from FINAL_manifest_v39.json: path -> set(sha)"""
import json
MAN = '/home/claude/s1spec/step4/p2/out_v39/FINAL_manifest_v39.json'
def pins():
    m = json.load(open(MAN)); found = {}
    def walk(o):
        if isinstance(o, dict):
            if 'path' in o and 'sha256' in o and isinstance(o['sha256'], str): found.setdefault(o['path'], set()).add(o['sha256'])
            for k, v in o.items():
                if isinstance(k, str) and k.startswith('/home/') and isinstance(v, str) and len(v) == 64: found.setdefault(k, set()).add(v)
                walk(v)
        elif isinstance(o, list):
            for x in o: walk(x)
    walk(m); return found
if __name__ == '__main__':
    import sys
    f = pins()
    for k in sorted(f):
        if any(s in k for s in sys.argv[1:]): print(k, sorted(f[k]))
