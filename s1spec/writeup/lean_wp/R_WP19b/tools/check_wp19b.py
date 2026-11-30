#!/usr/bin/env python3
"""R_WP19b checks (read-only, no Lean). usage: nice -n 19 python3 -B tools/check_wp19b.py
1 snap2 hashes = SHA256SUMS = live U1P files; snap (18 files) still = live
2 committed statement files: working tree == blob at 090371e
3 headline theorem has the literal committed statement as type; Bmod_closed_zero binder list == statement's + f3
4 final compile log of each snap2 file: snapshot sha at start and end, rc=0, no error; every U1P import compiled before
5 tokens; guards standard + name-matched; no U1/* (or Step3 statement) name re-declared in U1P; no notation/macro/attribute tricks
6 int_lint / int_plus_lint on the 7 files (and all 25)
"""
import hashlib, os, re, subprocess, sys, glob
WP = "/home/claude/s1spec/writeup/lean_wp/WP19"; SNAP = WP + "/snap"; SNAP2 = WP + "/snap2"; LOGS = WP + "/logs"
REPO = "/mnt/c/Users/micahw/agents/lean/CWFlow"; HC = REPO + "/CWFlow/Hairclip"
ok = True
def chk(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (" " + extra if extra else ""))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
rd = lambda p: open(p, encoding="utf-8").read().replace("\r\n", "\n")
def sums_of(d): return dict((l.split()[1], l.split()[0]) for l in open(d + "/SHA256SUMS"))
s1, s2 = sums_of(SNAP), sums_of(SNAP2)
f2 = sorted(os.path.basename(f) for f in glob.glob(SNAP2 + "/*.lean"))
chk("1a snap2: 7 files, all in SHA256SUMS", len(f2) == 7 and set(f2) == set(s2), str(f2))
chk("1b snap2 == SHA256SUMS", all(sha(f"{SNAP2}/{f}") == s2[f] for f in f2))
chk("1c snap2 == live U1P", all(sha(f"{HC}/U1P/{f}") == s2[f] for f in f2))
chk("1d snap (18) == SHA256SUMS == live U1P", len(s1) == 18 and all(sha(f"{SNAP}/{f}") == h == sha(f"{HC}/U1P/{f}") for f, h in s1.items()))
live = sorted(os.path.basename(f) for f in glob.glob(HC + "/U1P/*.lean"))
chk("1e live U1P = snap ∪ snap2 (no unsnapshotted file)", set(live) == set(s1) | set(s2), str(sorted(set(live) - set(s1) - set(s2))))
head = subprocess.run(["git", "-C", REPO, "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
print("   HEAD =", head)
com = [f"CWFlow/Hairclip/U1/{f}" for f in ("Defs.lean", "U1Statement.lean", "GraphStatement.lean", "ModStatement.lean", "Check.lean")] + \
      [f"CWFlow/Hairclip/{f}" for f in ("BSMembers.lean", "DefsChart.lean", "DefsEnergy.lean", "DefsWellDefined.lean", "GSUnique.lean", "GSUniqueStatement.lean", "DefsCutoff.lean", "Shrinker.lean")]
bad = []
for p in com:
    r = subprocess.run(["git", "-C", REPO, "show", f"090371e:{p}"], capture_output=True)
    if r.returncode or r.stdout.replace(b"\r\n", b"\n") != open(f"{REPO}/{p}", "rb").read().replace(b"\r\n", b"\n"): bad.append(p)
chk("2 committed statement/definition files unchanged vs 090371e", head == "090371e" and not bad, str(bad))
B = rd(f"{SNAP2}/BmodC.lean")
chk("3a theorem Bmod_closed_holds : Bmod_closed_statement := by", "theorem Bmod_closed_holds : Bmod_closed_statement := by" in B)
st = rd(f"{HC}/U1/ModStatement.lean")
norm = lambda s: re.sub(r"\s+", " ", s).strip()
m = re.search(r"def Bmod_closed_statement : Prop :=(.*?)\n\nset_option", st, re.S); stmt = norm(m.group(1))
z = norm(re.search(r"theorem Bmod_closed_zero (.*?):= by", B, re.S).group(1))
I = "{t : ℝ | t₀ < t ∧ (t : EReal) < Tend}"
chk("3b statement text has the expected shape", stmt.startswith("∀ (S : Shrinker) (D : Step3.SlowData) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ), IsCDF " + I + " γ → SymAbout " + I + " γ θtip → SigmaTipBox S → ∀ s₀ s ℓ₀ : ℝ, t₀ < s₀ → (s : EReal) < Tend → 0 < ℓ₀ → IsClosed (BmodSet S D γ θtip Λbar ∩ {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1})"))
chk("3c Bmod_closed_zero: same hypotheses + Continuous D.f3; set = (𝔅_mod ∩ {c=0}) ∩ slab",
    all(t in z for t in ["(hγ : IsCDF " + I + " γ)", "(hsym : SymAbout " + I + " γ θtip)", "(htip : SigmaTipBox S)", "(hf3 : Continuous D.f3)",
                         "(hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀)",
                         "IsClosed (BmodSet S D γ θtip Λbar ∩ {P : P4 | ∀ j : Fin 3, cMod S D γ θtip j P = 0} ∩ {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1})"]))
# 4
fin = {}
for f in sorted(set(s1) | set(s2)):
    b = f[:-5]; ls = sorted(glob.glob(f"{LOGS}/raw_U1P_{b}_*.log"), key=lambda p: int(re.search(r"_(\d+)\.log", p).group(1)))
    t = open(ls[-1], encoding="utf-8", errors="replace").read(); h = {**s1, **s2}[f]
    fin[b] = (re.search(r"^# (\S+) compile", t, re.M).group(1), re.search(r"# end (\S+)", t).group(1))
    good = t.count(h) == 2 and re.search(r"rc=0 killed=False", t) and "error" not in t.lower() and "sorry" not in t.lower()
    if f in s2: chk(f"4a {b}: final log sha(start,end)=snap2, rc=0, no error/sorry", good, os.path.basename(ls[-1]) + " warn=%d" % t.count("warning"))
    elif not good: chk(f"4a {b} (snap)", False)
for f in f2:
    b = f[:-5]
    for imp in re.findall(r"^import CWFlow\.Hairclip\.U1P\.(\w+)", rd(f"{SNAP2}/{f}"), re.M):
        chk(f"4b {imp} final compile ended before {b} final compile started", fin[imp][1] < fin[b][0], f"{fin[imp][1][11:19]} < {fin[b][0][11:19]}")
# 5
tok = re.compile(r"\b(sorry|admit|native_decide|implemented_by|maxHeartbeats|unsafe|extern|opaque|csimp|ofReduceBool|trustCompiler|decide\s*:=|synthInstance\.maxHeartbeats)\b|^\s*(axiom|private axiom|macro|macro_rules|syntax|notation|local notation|infix|prefix|elab|attribute|set_option|instance|run_cmd|#eval|open .* hiding|export)\b", re.M)
def strip(s):
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), s, flags=re.S); return re.sub(r"--.*", "", s)
names = set()
for p in glob.glob(f"{HC}/U1/*.lean") + [f"{HC}/{x}" for x in ("DefsChart.lean", "DefsEnergy.lean", "BSMembers.lean", "GSUniqueStatement.lean", "DefsWellDefined.lean", "GSUnique.lean")]:
    names |= set(re.findall(r"^(?:noncomputable\s+)?(?:def|theorem|structure|abbrev|lemma)\s+([\w'.]+)", strip(rd(p)), re.M))
hits, guards, badg, decl, heads = [], 0, [], [], {}
for f in f2:
    raw = rd(f"{SNAP2}/{f}"); s = strip(raw)
    hits += [(f, m.group(0).strip()) for m in tok.finditer(s)]
    for m in re.finditer(r"/-- info: '([^']+)' depends on axioms: \[([^\]]*)\] -/\s*#guard_msgs in #print axioms (\S+)", raw):
        guards += 1; heads.setdefault(m.group(3), []).append(f)
        if m.group(2) != "propext, Classical.choice, Quot.sound" or not m.group(1).endswith("." + m.group(3)): badg.append((f, m.group(1)))
    chk(f"5a {f}: every '#print axioms' is under #guard_msgs", len(re.findall(r"#print axioms", s)) == len(re.findall(r"#guard_msgs in #print axioms", s)))
    decl += [(f, n) for n in re.findall(r"^(?:noncomputable\s+)?(?:def|theorem|structure|abbrev|lemma)\s+([\w'.]+)", s, re.M) if n in names]
    ths = re.findall(r"^theorem\s+([\w'.]+)", s, re.M)
    print(f"   {f}: {len(raw.splitlines())} lines; theorems: {', '.join(ths)}")
chk("5b token / command scan clean (sorry, axiom, native_decide, macro, notation, attribute, set_option, instance, ...)", not hits, str(hits))
chk(f"5c {guards} axiom guards, all standard and name-matched", guards > 0 and not badg, str(badg))
print("   guarded:", ", ".join(f"{k}({len(v)})" for k, v in heads.items()))
chk("5d no committed statement/definition name re-declared in snap2", not decl, str(decl))
allU1P = strip("\n".join(rd(f"{HC}/U1P/{f}") for f in live))
dup = [n for n in ("Bmod_closed_statement", "BmodSet", "GS", "GSat", "OMod", "OGS", "ContSet", "SolvesOn", "tipChart_unique") if re.search(r"^(?:def|theorem|structure|abbrev)\s+" + n + r"\b", allU1P, re.M)]
chk("5e key names not shadowed anywhere in live U1P", not dup, str(dup))
# 6
for tool in ("/home/claude/s1spec/writeup/lean_wp/R_K6/tools/int_lint.py", "/home/claude/s1spec/writeup/lean_wp/WP23a_L2/tools/int_plus_lint.py"):
    for label, fs in (("7 snap2", [f"{SNAP2}/{f}" for f in f2]), ("25 live", [f"{HC}/U1P/{f}" for f in live])):
        r = subprocess.run([sys.executable, "-B", tool] + fs, capture_output=True, text=True)
        chk(f"6 {os.path.basename(tool)} on {label} files: rc=0", r.returncode == 0, (r.stdout.strip().splitlines() or [""])[-1])
print("ALL PASS" if ok else "SOME FAIL"); sys.exit(0 if ok else 1)
