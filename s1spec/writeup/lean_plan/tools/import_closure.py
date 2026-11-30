#!/usr/bin/env python3
"""Read-only import-graph measurement for CWFlow (no Lean run).
For every CWFlow module: transitive import closure, size of its .olean files (proxy for the
commit charge of importing it), split by package, and flags (bare `import Mathlib`, IsFlow, flowVel).
usage: nice -n 19 python3 import_closure.py > import_closure.tsv
"""
import os, re, sys, json
L = "/mnt/c/Users/micahw/agents/lean"
TC = "/mnt/c/Users/micahw/.elan/toolchains/leanprover--lean4---v4.33.1"
P = L + "/MM/.lake/packages"
ROOTS = [("CWFlow", L + "/CWFlow", L + "/CWFlow/.lake/build/lib/lean"),
         ("ShortTime", L + "/MM", L + "/MM/.lake/build/lib/lean")]
for p in os.listdir(P):
    ROOTS.append((p, P + "/" + p, P + "/" + p + "/.lake/build/lib/lean"))
ROOTS.append(("core", TC + "/src/lean", TC + "/lib/lean"))
IMP = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»']+)", re.M)
CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "closure_cache.json")
# CWFlow's own files are never cached (they change); Mathlib/packages/ShortTime are (pinned toolchain)
cache = {k: tuple(v) for k, v in json.load(open(CACHE)).items() if v[0] not in ("CWFlow", None)} if os.path.exists(CACHE) else {}
def header_imports(f):
    """imports of the module header only: skip comments, stop at the first other token"""
    t = open(f, encoding="utf-8", errors="replace").read()
    i, n, out = 0, len(t), []
    while i < n:
        if t[i].isspace(): i += 1; continue
        if t.startswith("--", i):
            j = t.find("\n", i); i = n if j < 0 else j + 1; continue
        if t.startswith("/-", i):
            d, i = 1, i + 2
            while i < n and d:
                if t.startswith("/-", i): d += 1; i += 2
                elif t.startswith("-/", i): d -= 1; i += 2
                else: i += 1
            continue
        m = re.compile(r"(?:module\b|prelude\b)").match(t, i)
        if m: i = m.end(); continue
        m = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»']+)").match(t, i)
        if not m: break
        out.append(m.group(1)); i = m.end()
    return out
def info(mod):
    if mod in cache: return cache[mod]
    rel = mod.replace(".", "/")
    r = (None, 0, [])
    for name, src, lib in ROOTS:
        f = src + "/" + rel + ".lean"
        if os.path.exists(f):
            sz = 0
            for ext in (".olean", ".olean.private", ".olean.server"):
                try: sz += os.path.getsize(lib + "/" + rel + ext)
                except OSError: pass
            r = (name, sz, header_imports(f)); break
    cache[mod] = r
    return r
def closure(root):
    seen, st = set(), [root]
    while st:
        m = st.pop()
        if m in seen: continue
        seen.add(m); st.extend(info(m)[2])
    return seen
def report_set(names):
    c = set()
    for n in names: c |= closure(n)
    by = {}
    for x in c:
        n, sz, _ = info(x); by[n] = by.get(n, 0) + sz
    heavy = sorted(x for x in c if x in ("Mathlib", "CWFlow.Flow.GraphUnique", "CWFlow.Scalar.Pointwise", "CWFlow.Weinstein.Global"))
    print(f"{' '.join(names)}\t{len(c)} modules\t{sum(by.values())/2**20:.0f} MB total\t" +
          " ".join(f"{k}={v/2**20:.0f}" for k, v in sorted(by.items(), key=lambda kv: -kv[1]) if k) + f"\theavy={heavy}")
def main():
    if len(sys.argv) > 1:
        # usage: import_closure.py Mod.A Mod.B / Mod.C ...  (closure of hypothetical import lists, separated by " / ")
        for grp in " ".join(sys.argv[1:]).split(" / "):
            report_set(grp.split())
        json.dump(cache, open(CACHE, "w")); return
    mods = []
    for d, _, fs in os.walk(L + "/CWFlow/CWFlow"):
        for f in fs:
            if f.endswith(".lean"):
                mods.append(os.path.relpath(d + "/" + f, L + "/CWFlow")[:-5].replace("/", "."))
    allm = len(closure("Mathlib")); 
    msz = sum(info(m)[1] for m in closure("Mathlib"))
    print(f"# full Mathlib closure: {allm} modules, {msz/2**20:.0f} MB oleans")
    print("module\tlines\ttotal_MB\tmathlib_MB\tmathlib_mods\tDG_MB\tShortTime_MB\tCWFlow_MB\tCWFlow_mods\tbareMathlib\tIsFlow\tflowVel\tclass")
    rows = []
    for m in sorted(mods):
        c = closure(m) - {m}
        by = {}
        cnt = {}
        for x in c:
            n, s, _ = info(x)
            by[n] = by.get(n, 0) + s; cnt[n] = cnt.get(n, 0) + 1
        tot = sum(by.values())
        bare = "Mathlib" in c
        isf = "CWFlow.Flow.GraphUnique" in c or m == "CWFlow.Flow.GraphUnique"
        fv = "CWFlow.Scalar.Pointwise" in c or m == "CWFlow.Scalar.Pointwise"
        nonm = cnt.get("CWFlow", 0) + cnt.get("ShortTime", 0) + cnt.get("DifferentialGeometry", 0)
        cls = "HEAVY" if (bare or isf or fv) else ("LIGHT-M" if nonm == 0 else "LIGHT")
        lines = sum(1 for _ in open(L + "/CWFlow/" + m.replace(".", "/") + ".lean", encoding="utf-8", errors="replace"))
        print("\t".join(str(v) for v in [m, lines, f"{tot/2**20:.0f}", f"{by.get('mathlib',0)/2**20:.0f}", cnt.get("mathlib", 0),
              f"{by.get('DifferentialGeometry',0)/2**20:.0f}", f"{by.get('ShortTime',0)/2**20:.0f}", f"{by.get('CWFlow',0)/2**20:.0f}",
              cnt.get("CWFlow", 0), int(bare), int(isf), int(fv), cls]))
    json.dump(cache, open(CACHE, "w"))
main()
