#!/usr/bin/env python3
"""LU_W3 exact Lean-shaped pre-check for M6a InnerSpec (inner ramp), same route as pre_outer.py:
Lean CZ tables -> termwise |c||X_m||a_ir||z_a||z_b| -> PUAJets majorants at the RAMP box (Fa/Fb_ramp literals,
M1 = 52/100, Um = 1/80) -> Young -> per (class, m) exact <= NumUHairComps comps_Kraw/Kz literals.
Plus: the fold/cubic literal arithmetic used by InnerSpec: lit_W33*C_eta/3 + Kz_2_222 <= lit_c33, Kz_2_223 <= lit_c223.
"""
import os, re, json
from fractions import Fraction as Fr
from collections import defaultdict
D = os.path.dirname(os.path.abspath(__file__))
pre = {"__file__": os.path.join(D, "pre_outer.py")}
exec(compile(open(os.path.join(D, "pre_outer.py")).read().replace("\nmain()\n", "\n"), "pre_outer.py", "exec"), pre)
LEAN = pre["LEAN"]
pre["Um"] = Fr(1, 80)
s = open(os.path.join(LEAN, "LemmaU", "NumUHair.lean"), encoding="utf-8").read()
g = lambda n: Fr(re.search(rf"\n  {n} : Q\.{n} ≤ ([0-9.e+-]+)\n", s).group(1))
Fa = [g(f"Fa_{k}_ramp") for k in range(5)]; Fb = [g(f"Fb_{k}_ramp") for k in range(5)]
A = pre["ajet"](Fa, Fb)
cs = open(os.path.join(LEAN, "LemmaU", "NumUHairComps.lean"), encoding="utf-8").read()
cp = {m.group(1): {int(a): Fr(b) for a, b in re.findall(r"\((\d+), ([0-9.e+-]+)\)", m.group(2))}
      for m in re.finditer(r"def comps_(K\w+) : UComps := \[(.*?)\]", cs)}
cz = pre["load_cz"]()
res = {"levels": {}, "fail": []}
for j in range(3):
    signed = defaultdict(Fr)
    for i in range(3):
        for c, m, r, ab in cz[(j, i)]: signed[(m, i, r, ab)] += c
    cls = defaultdict(lambda: defaultdict(Fr))
    for (m, i, r, (a, b)), c in signed.items():
        if m == 0 or c == 0: continue
        for zk, v in A[(i, r)].items():
            w = abs(c) * v
            if zk == ():
                if a == b: cls[f"Kraw_{j}{a}"][m] += w
                else: cls[f"Kraw_{j}{a}"][m] += w / 2; cls[f"Kraw_{j}{b}"][m] += w / 2
            elif len(zk) == 1:
                cls[f"Kz_{j}_{''.join(map(str, sorted((a, b) + zk)))}"][m] += w
            else: res["fail"].append(("quartic", j, m, i, r, a, b))
    rows = []
    for name, d in sorted(cls.items()):
        if name not in cp: res["fail"].append(("class missing", name)); continue
        for m, ex in sorted(d.items()):
            lit = cp[name].get(m)
            ok = lit is not None and ex <= lit
            rows.append(dict(cls=name, m=m, room=float((lit - ex) / lit) if lit else None, ok=ok))
            if not ok: res["fail"].append(("coef", name, m, float(ex), lit and float(lit)))
    # every literal class has a Lean producer? (extra literal classes are harmless)
    res["levels"][j] = rows
num = lambda n: Fr(re.search(rf"def {n} : ℝ := ([0-9.e+-]+)", s).group(1))
Ceta = g("C_eta"); Kz222 = g("Kz_2_222"); Kz223 = g("Kz_2_223")
c33 = num("lit_W33") * Ceta / 3 + Kz222
res["c33"] = dict(need=float(c33), lit=float(num("lit_c33")), ok=c33 <= num("lit_c33"))
res["c223"] = dict(need=float(Kz223), lit=float(num("lit_c223")), ok=Kz223 <= num("lit_c223"))
for k in ("c33", "c223"):
    if not res[k]["ok"]: res["fail"].append(k)
res["verdict"] = "PASS" if not res["fail"] else "FAIL"
json.dump(res, open(os.path.join(D, "..", "out", "pre_inner.json"), "w"), indent=1, default=str)
for j in range(3):
    for r in res["levels"][j]: print(j, r["cls"], r["m"], "%.3e" % r["room"] if r["room"] is not None else None, r["ok"])
print("c33", res["c33"], "c223", res["c223"]); print(res["verdict"], res["fail"])
