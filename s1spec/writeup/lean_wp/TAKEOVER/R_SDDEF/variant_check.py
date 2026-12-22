"""R_SDDEF: the planB/c4switch c4fun variant (f483ff1c, fast arb_poly corrections) vs v3 c4fun (2b9ded5d): overlapping jets."""
import sys; sys.dont_write_bytecode = True
import importlib.util
from flint import arb
sys.path.insert(0, '/home/claude/s1spec/step3nl'); sys.path.insert(0, '/home/claude/s1spec/step3')
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
A = load('c4v3', '/home/claude/s1spec/step3nl_v4c/agent_int/v3/c4fun.py')
B = load('c4pb', '/home/claude/s1spec/step3nl_v4c/agent_int/planB/c4fun.py')
bad = 0; n = 0
for nm in ('PSI', 'H2'):
    a, b = getattr(A, nm), getattr(B, nm)
    for e, P in enumerate(a.pieces):
        for t in (0.0, 0.31, 0.77, 1.0):
            x = P.a + (P.b - P.a) * arb(t)
            ja = a.piece_jets(e, x, 5); jb = b.piece_jets(e, x, 5)
            for u, v in zip(ja, jb):
                n += 1
                if not u.overlaps(v): bad += 1; print('MISMATCH', nm, e, t, u, v)
print('compared', n, 'mismatches', bad)
