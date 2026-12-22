"""c4transfer shim (Dec 21, 2026).  Imported BEFORE a producer script.  mode 'c3': imports the jet modules unchanged
(baseline reproduction).  mode 'c4': replaces the C^3 Hermite corrections of psi3fun / h2fun (degree 7, jets 0..3) by the
C^4 corrections of step3nl_v4c/agent_int/v3/c4fun.py (degree 9, jets 0..4) -- i.e. psi3^, h2^ become c4fun.PSI, c4fun.H2,
the objects that the Lean unit SDDef defines (psi3C, h2C).  Raw Chebyshev pieces and the far extension (x >= 28) are shared
and untouched.  Every access path used by the producers is patched:
  MOD.Hcorr(P, x, n)       (u_box / jets_any / psi_iv / bg2.psi_series paths)
  P.Hd (h2res.jets path)    rebuilt as arb_poly from c4fun Hl/Hr and the degree-9 basis HB
and the C^3 data P.Hl, P.Hr, MOD.HB are set to None so that any unpatched access path crashes instead of silently using C^3 data.
Patching is done by a post-import hook (fires right after the producer itself imports psi3fun / h2res), so the import order and the
global arb precision (several modules set ctx.prec at import) are exactly those of the original run; the hook work runs at
prec >= 200 and restores ctx.prec afterwards."""
import sys, hashlib
sys.dont_write_bytecode = True
EXPECT = {'/home/claude/s1spec/step3nl/psi3fun.py': '0e1c49c2', '/home/claude/s1spec/step3nl/h2fun.py': '87f88e8f',
          '/home/claude/s1spec/step3nl/h2res.py': '1fb14295', '/home/claude/s1spec/step3nl_v4c/agent_int/v3/c4fun.py': '2b9ded5d'}
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
for p, h in EXPECT.items(): assert sha(p).startswith(h), p
from flint import arb, arb_poly, ctx
import importlib.abc, importlib.machinery
MODE = None; STATE = {}
JETS = ('/home/claude/s1spec/step3nl/psi3fun.py', '/home/claude/s1spec/step3nl/h2fun.py', '/home/claude/s1spec/step3nl/h2res.py')
def _c4():
    if 'C4F' in STATE: return STATE['C4F']
    p0 = ctx.prec; ctx.prec = max(p0, 200)
    # private module name: producers that import a c4fun themselves must load THEIR OWN copy (the planB / c4switch copies define the same functions
    # with another ball evaluation; masking them changed c2_t3d, c3_modx, c4_hardy in the first c4_1 run)
    saved = list(sys.path)
    import importlib.util
    sp_ = importlib.util.spec_from_file_location('c4fun_c4shim', '/home/claude/s1spec/step3nl_v4c/agent_int/v3/c4fun.py')
    C4F = importlib.util.module_from_spec(sp_); sys.modules['c4fun_c4shim'] = C4F; sp_.loader.exec_module(C4F)
    sys.path[:] = saved                      # c4fun inserts step3nl/step3 into sys.path: undo, keep the script's own path order
    F, Hf = sys.modules['psi3fun'], sys.modules['h2fun']
    assert F.__file__ == JETS[0] and Hf.__file__ == JETS[1] and C4F.F3 is F and C4F.H3 is Hf
    for MOD, C in ((F, C4F.PSI), (Hf, C4F.H2)):
        assert C.M is MOD and C.pieces is MOD.PIECES
        idx = {id(P): e for e, P in enumerate(MOD.PIECES)}
        def Hcorr(P, x, n, C=C, idx=idx): return C.corr(idx[id(P)], x, n)
        MOD.Hcorr = Hcorr
    STATE['C4F'] = C4F; ctx.prec = p0
    return C4F
def _patch_h2res(HR):
    p0 = ctx.prec; ctx.prec = max(p0, 200)
    C4F = _c4(); F, Hf = HR.F, HR.Hf
    assert F is sys.modules['psi3fun'] and Hf is sys.modules['h2fun']
    HBP = {(s, d): arb_poly([arb(c.p) / arb(c.q) for c in C4F.HB[(s, d)]]) for s in ('L', 'R') for d in range(C4F.NJET)}
    for MOD, C in ((F, C4F.PSI), (Hf, C4F.H2)):
        for e, P in enumerate(MOD.PIECES):
            L = P.b - P.a; Hp = arb_poly([arb(0)])
            for d in range(C4F.NJET):
                if C.Hl[e][d] != 0: Hp = Hp + HBP[('L', d)] * (C.Hl[e][d] * L ** d)
                if C.Hr[e][d] != 0: Hp = Hp + HBP[('R', d)] * (C.Hr[e][d] * L ** d)
            P.Hd = [Hp]
            for _ in range(HR.NJ): P.Hd.append(P.Hd[-1].derivative())
            P.Hl = None; P.Hr = None               # C^3 data: any unpatched access path now crashes
        MOD.HB = None; MOD.build_corrections = None; MOD.JUMPS = None
    # self-check: both patched access paths reproduce c4fun jets
    for MOD, C in ((F, C4F.PSI), (Hf, C4F.H2)):
        for xv in (0.0, 0.37, 3.3, 12.2, 21.7, 27.5, 27.999):
            X = arb(xv); e = [i for i, P in enumerate(MOD.PIECES) if P.af <= xv <= P.bf][0]
            ref = C.piece_jets(e, X, 5)
            for got in (HR.jets(MOD, MOD.PIECES[e], X, 5), HR.jets_any(MOD, X, xv)):
                for a, b in zip(got, ref): assert (a - b).contains(0) and abs(a - b).upper() < 1e-20, (xv, a, b)   # enclosures of the same real must overlap
    STATE['h2res_patched'] = True; ctx.prec = p0
class _Loader(importlib.abc.Loader):
    def __init__(self, inner): self.inner = inner
    def create_module(self, spec): return self.inner.create_module(spec)
    def exec_module(self, module):
        self.inner.exec_module(module)
        f = getattr(module, '__file__', '')
        if f == JETS[2]: _patch_h2res(module)
        elif f == JETS[0]: _c4()
class _Finder(importlib.abc.MetaPathFinder):
    def find_spec(self, name, path, target=None):
        if name not in ('psi3fun', 'h2res'): return None
        spec = importlib.machinery.PathFinder.find_spec(name, path)
        if spec is None or spec.origin not in JETS: return spec
        spec.loader = _Loader(spec.loader); return spec
def activate(mode):
    global MODE
    assert mode in ('c3', 'c4') and MODE is None and not any(m in sys.modules for m in ('psi3fun', 'h2fun', 'h2res'))
    MODE = mode
    if mode == 'c4': sys.meta_path.insert(0, _Finder())
def report():
    """called after the script: confirms the patch was applied to every jet module the script loaded"""
    loaded = [m for m in ('psi3fun', 'h2fun', 'h2res') if m in sys.modules]
    if MODE == 'c4':
        if 'psi3fun' in loaded or 'h2fun' in loaded: assert 'C4F' in STATE
        if 'h2res' in loaded: assert STATE.get('h2res_patched')
    return dict(mode=MODE, jet_modules_loaded=loaded, c4_patched=('C4F' in STATE), h2res_patched=bool(STATE.get('h2res_patched')))
