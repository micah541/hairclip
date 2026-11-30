#!/usr/bin/env python3
"""Hygiene checks for WP-19e (review R_WP19e). Read-only. usage: check_wp19e.py"""
import hashlib, re, subprocess, sys, os, glob
W = "/home/claude/s1spec/writeup/lean_wp"
R = "/mnt/c/Users/micahw/agents/lean/CWFlow"
U = R + "/CWFlow/Hairclip/U1P"
FILES = ["U1DGlue", "RayFamilyV", "U1DVStatement", "U1DV", "U1CStatement", "U1C"]
FINAL = {"U1DGlue": 2, "RayFamilyV": 2, "U1DVStatement": 1, "U1DV": 2, "U1CStatement": 1, "U1C": 3}
ok = True
def chk(name, cond, extra=""):
    global ok
    ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (" " + extra if extra else ""))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
sums = dict((l.split()[1], l.split()[0]) for l in open(W + "/WP19e/snap/SHA256SUMS"))
def strip(src):
    out, i, d = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i): d += 1; i += 2; continue
        if d and src.startswith("-/", i): d -= 1; i += 2; continue
        if d: i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = len(src) if j < 0 else j; continue
        out.append(src[i]); i += 1
    return "".join(out)
STD = "depends on axioms: [propext, Classical.choice, Quot.sound]"
BAD = ["sorry", "native_decide", "implemented_by", "maxHeartbeats", "admit", "unsafe", "opaque", "extern",
       "notation", "macro", "attribute", "instance", "decide", "ofReduceBool", "csimp", "elab", "syntax"]
nguards = 0
for f in FILES:
    live, snap = f"{U}/{f}.lean", f"{W}/WP19e/snap/{f}.lean"
    h = sha(live)
    chk(f"{f}: live == snap == SHA256SUMS", h == sha(snap) == sums[f + ".lean"], h[:16])
    log = open(f"{W}/WP19e/logs/raw_U1P_{f}_{FINAL[f]}.log", encoding="utf-8").read()
    later = glob.glob(f"{W}/WP19e/logs/raw_U1P_{f}_{FINAL[f]+1}.log")
    chk(f"{f}: final log is last", not later)
    chk(f"{f}: log start/end hash = current", log.count(h) == 2)
    chk(f"{f}: rc=0 killed=False", "rc=0 killed=False" in log)
    chk(f"{f}: no warning/error in final log", not re.search(r"warning|error", log))
    chk(f"{f}: heavy=[]", "heavy=[]" in log)
    src = open(live, encoding="utf-8").read(); code = strip(src)
    ax = re.findall(r"#print axioms (\w+)", code)
    g = re.findall(r"/-- info: '[^']+' (depends on axioms: \[[^\]]*\]) -/\s*#guard_msgs in #print axioms", src)
    chk(f"{f}: {len(ax)} axiom prints all guarded std", len(ax) == len(g) and all(x == STD for x in g))
    nguards += len(g)
    hits = [b for b in BAD if re.search(r"(?<![\w.])" + b + r"(?![\w'])", code)]
    so = re.findall(r"set_option\s+(\S+)", code)
    chk(f"{f}: no forbidden tokens", not hits, str(hits))
    chk(f"{f}: set_option only pp.parens", set(so) <= {"pp.parens"}, str(sorted(set(so))))
    chk(f"{f}: no axiom decl", not re.search(r"^\s*axiom\s", code, re.M))
    pr = re.findall(r"^#print (?!axioms)(\w+)", code, re.M)
    chk(f"{f}: plain #print only in statement files", (not pr) or f.endswith("Statement"), str(pr))
print("guards total:", nguards)
chk("12 guards", nguards == 12)
# literal conclusion of sa_smooth_of_modulation vs SAHypT.smooth
norm = lambda s: re.sub(r"\s+", " ", s).strip()
hyp = open(R + "/CWFlow/Hairclip/SAD1/HypT.lean", encoding="utf-8").read()
m = re.search(r"smooth : (ContDiffOn.*?)\n  u_smooth", hyp, re.S); T = norm(m.group(1))
gl = open(U + "/U1DGlue.lean", encoding="utf-8").read()
m2 = re.search(r"theorem sa_smooth_of_modulation.*?\) :\s*(ContDiffOn.*?) := by", gl, re.S)
chk("sa_smooth_of_modulation conclusion == SAHypT.smooth (literal)", norm(m2.group(1)) == T, T)
# statements literally proved
chk("U1dV_holds : U1dV_statement", "theorem U1dV_holds : U1dV_statement := by" in open(U + "/U1DV.lean", encoding="utf-8").read())
chk("U1c_holds : U1c_statement", "theorem U1c_holds : U1c_statement := by" in open(U + "/U1C.lean", encoding="utf-8").read())
chk("U1cK_statement not claimed proved", not re.search(r":\s*U1cK_statement\s*:=", "".join(open(f"{U}/{f}.lean", encoding="utf-8").read() for f in FILES)))
# lints
for tool in [W + "/R_K6/tools/int_lint.py", W + "/WP23a_L2/tools/int_plus_lint.py"]:
    r = subprocess.run([sys.executable, tool] + [f"{U}/{f}.lean" for f in FILES], capture_output=True, text=True)
    chk(os.path.basename(tool) + " rc=0", r.returncode == 0, (r.stdout.strip().splitlines() or [""])[-1])
# frozen snapshots
for d in ["WP19", "WP19d"]:
    bad = []
    for p in glob.glob(f"{W}/{d}/snap/*.lean"):
        b = os.path.basename(p)
        cands = [c for c in (f"{U}/{b}", f"{R}/CWFlow/HairclipGlue/{b}", f"{R}/HairclipGlue/{b}") if os.path.exists(c)]
        if not cands or sha(cands[0]) != sha(p): bad.append(b)
    chk(f"{d} snapshot files == live", not bad, str(bad))
# committed files
r = subprocess.run(["git", "-C", R, "status", "--porcelain", "--", "CWFlow/Hairclip", "CWFlow/HairclipGlue", "CWFlow/Curve"], capture_output=True, text=True)
mod = [l for l in r.stdout.splitlines() if not l.startswith("??")]
chk("no tracked Hairclip/HairclipGlue file modified vs HEAD", not mod, str(mod[:5]))
r = subprocess.run(["git", "-C", R, "rev-parse", "--short", "HEAD"], capture_output=True, text=True)
chk("HEAD 090371e", r.stdout.strip() == "090371e", r.stdout.strip())
print("OVERALL", "PASS" if ok else "FAIL")
