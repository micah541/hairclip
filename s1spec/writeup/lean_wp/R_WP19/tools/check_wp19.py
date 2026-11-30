#!/usr/bin/env python3
"""R_WP19 checks (read-only, no Lean). usage: python3 -B check_wp19.py
1 snapshot hashes = SHA256SUMS = live repo U1P files
2 committed U1/*.lean, EIS/Hyp.lean, SAD1/HypT.lean: working tree == git HEAD blob
3 hypothesis block of U1X_statement == that of U1_statement (text, whitespace-normalised)
4 headline theorems have the literal committed statement as type
5 final compile log of each file: sha256 of snapshot, rc=0; final compile of every U1P import precedes the importer's
6 token scan; every '#print axioms' guard is the standard triple; no name of U1/* re-declared in U1P
"""
import hashlib, os, re, subprocess, sys, glob
WP = "/home/claude/s1spec/writeup/lean_wp/WP19"; SNAP = WP + "/snap"; LOGS = WP + "/logs"
REPO = "/mnt/c/Users/micahw/agents/lean/CWFlow"; HC = REPO + "/CWFlow/Hairclip"
ok = True
def chk(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (" " + extra if extra else ""))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
# 1
sums = dict((l.split()[1], l.split()[0]) for l in open(SNAP + "/SHA256SUMS"))
files = sorted(os.path.basename(f) for f in glob.glob(SNAP + "/*.lean"))
chk("1a 18 files, all in SHA256SUMS", len(files) == 18 and set(files) == set(sums))
chk("1b snapshot == SHA256SUMS", all(sha(f"{SNAP}/{f}") == sums[f] for f in files))
live = [f for f in files if not os.path.exists(f"{HC}/U1P/{f}") or sha(f"{HC}/U1P/{f}") != sums[f]]
chk("1c snapshot == live repo U1P", not live, str(live))
# 2
head = subprocess.run(["git", "-C", REPO, "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
print("   HEAD =", head)
com = [f"CWFlow/Hairclip/U1/{f}" for f in ("Defs.lean", "U1Statement.lean", "GraphStatement.lean", "ModStatement.lean", "Check.lean")] \
    + ["CWFlow/Hairclip/EIS/Hyp.lean", "CWFlow/Hairclip/EIS/EIStatement.lean", "CWFlow/Hairclip/SAD1/HypT.lean", "CWFlow/Hairclip/BSMembers.lean"]
bad = []
for p in com:
    blob = subprocess.run(["git", "-C", REPO, "show", f"090371e:{p}"], capture_output=True).stdout
    wt = open(f"{REPO}/{p}", "rb").read()
    if blob.replace(b"\r\n", b"\n") != wt.replace(b"\r\n", b"\n"): bad.append(p)
chk("2 committed statement/consumer files unchanged vs 090371e", not bad, str(bad))
# 3
norm = lambda s: re.sub(r"\s+", " ", s).strip()
def hyps(src, name, concl):
    m = re.search(r"def " + name + r" : Prop :=(.*?)∃ \(W : Set \(ℝ × ℝ\)\) \(uC : ℝ × ℝ → ℝ\), " + concl, src, re.S)
    return norm(m.group(1)) if m else None
a = hyps(open(f"{HC}/U1/U1Statement.lean", encoding="utf-8").read(), "U1_statement", "U1Concl ")
b = hyps(open(f"{SNAP}/U1Main.lean", encoding="utf-8").read(), "U1X_statement", "U1ConclX ")
chk("3 U1X_statement hypotheses == U1_statement hypotheses", a is not None and a == b)
# 4
want = {"U1Main.lean": ["theorem U1X_holds : U1X_statement", "theorem U1_holds : U1_statement"],
        "ModA.lean": ["theorem modulation_a_holds : modulation_a_statement"], "ModB.lean": ["theorem modulation_b_holds : modulation_b_statement"],
        "ModC.lean": ["theorem modulation_c_holds : modulation_c_statement"], "Graph2.lean": ["theorem gsGap_open_holds : gsGap_open_statement"]}
for f, ls in want.items():
    s = open(f"{SNAP}/{f}", encoding="utf-8").read()
    for l in ls: chk("4 " + l, l + " := by" in s)
# 5
fin = {}
for f in files:
    b = f[:-5]; ls = sorted(glob.glob(f"{LOGS}/raw_U1P_{b}_*.log"), key=lambda p: int(re.search(r"_(\d+)\.log", p).group(1)))
    t = open(ls[-1], encoding="utf-8", errors="replace").read()
    stamp = re.search(r"# end (\S+)", t).group(1)
    fin[b] = stamp
    chk(f"5a {b}: final log has snapshot sha at start and end, rc=0, no error", t.count(sums[f]) == 2 and "rc=0" in t and "error" not in t.lower(), os.path.basename(ls[-1]))
for f in files:
    b = f[:-5]
    for imp in re.findall(r"^import CWFlow\.Hairclip\.U1P\.(\w+)", open(f"{SNAP}/{f}", encoding="utf-8").read(), re.M):
        chk(f"5b {imp} final compile before {b}", fin[imp] < fin[b], f"{fin[imp]} < {fin[b]}")
# 6
tok = re.compile(r"\b(sorry|admit|native_decide|implemented_by|maxHeartbeats|unsafe|extern|opaque|csimp|ofReduceBool|trustCompiler)\b|^\s*axiom\b", re.M)
def strip(s):
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), s, flags=re.S); return re.sub(r"--.*", "", s)
hits, guards, badg, decl = [], 0, [], []
names = set()
for p in glob.glob(f"{HC}/U1/*.lean"):
    names |= set(re.findall(r"^(?:def|theorem|structure|abbrev)\s+([\w']+)", strip(open(p, encoding="utf-8").read()), re.M))
for f in files:
    raw = open(f"{SNAP}/{f}", encoding="utf-8").read(); s = strip(raw)
    hits += [(f, m.group(0)) for m in tok.finditer(s)]
    for m in re.finditer(r"/-- info: '([^']+)' depends on axioms: \[([^\]]*)\] -/\s*#guard_msgs in #print axioms (\S+)", raw):
        guards += 1
        if m.group(2) != "propext, Classical.choice, Quot.sound" or not m.group(1).endswith("." + m.group(3)): badg.append((f, m.group(1)))
    chk(f"6a {f}: every '#print axioms' is under #guard_msgs", len(re.findall(r"#print axioms", s)) == len(re.findall(r"#guard_msgs in #print axioms", s)))
    decl += [(f, n) for n in re.findall(r"^(?:def|theorem|structure|abbrev)\s+([\w']+)", s, re.M) if n in names]
chk("6b token scan clean", not hits, str(hits))
chk(f"6c {guards} axiom guards, all standard and name-matched", guards > 0 and not badg, str(badg))
chk("6d no U1/* name re-declared in U1P", not decl, str(decl))
print("ALL PASS" if ok else "SOME FAIL"); sys.exit(0 if ok else 1)
