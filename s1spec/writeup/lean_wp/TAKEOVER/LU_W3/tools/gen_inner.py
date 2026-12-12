#!/usr/bin/env python3
"""Generate PUInnerAlg.lean body (absQI_j_m, lvlAlgI_j) and the PUInnerPt glue pieces (aLitR_i_r, per-level
pointwise proofs).  Same route as pre_inner.py (PASS).  Exact rationals."""
import os, re
from fractions import Fraction as Fr
from collections import defaultdict
D = os.path.dirname(os.path.abspath(__file__))
pre = {"__file__": os.path.join(D, "pre_outer.py")}
exec(compile(open(os.path.join(D, "pre_outer.py")).read().replace("\nmain()\n", "\n"), "pre_outer.py", "exec"), pre)
LEAN = pre["LEAN"]; pre["Um"] = Fr(1, 80)
src = open(os.path.join(LEAN, "LemmaU", "NumUHair.lean"), encoding="utf-8").read()
gl = lambda n: Fr(re.search(rf"\n  {n} : Q\.{n} ≤ ([0-9.e+-]+)\n", src).group(1))
Fa = [gl(f"Fa_{k}_ramp") for k in range(5)]; Fb = [gl(f"Fb_{k}_ramp") for k in range(5)]
A = pre["ajet"](Fa, Fb)
cs = open(os.path.join(LEAN, "LemmaU", "NumUHairComps.lean"), encoding="utf-8").read()
cp = {m.group(1): {int(a): Fr(b) for a, b in re.findall(r"\((\d+), ([0-9.e+-]+)\)", m.group(2))}
      for m in re.finditer(r"def comps_(K\w+) : UComps := \[(.*?)\]", cs)}
cz = pre["load_cz"]()

def q(x):
    x = Fr(x)
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℝ)"

CLS = {0: ["Kraw_00", "Kraw_01"],
       1: ["Kraw_10", "Kraw_11", "Kraw_12", "Kz_1_012", "Kz_1_112", "Kz_1_113", "Kz_1_122"],
       2: ["Kraw_20", "Kraw_21", "Kraw_22", "Kraw_23", "Kz_2_022", "Kz_2_023", "Kz_2_122", "Kz_2_123", "Kz_2_133",
           "Kz_2_222", "Kz_2_223"]}

def mono(name, zf):
    if name.startswith("Kraw_"): return f"{zf(int(name[-1]))} ^ 2"
    a, b, c = map(int, name.split("_")[2])
    A_ = lambda k: f"|{zf(k)}|"
    if (a, b, c) in [(1, 2, 2), (0, 2, 2), (2, 2, 2)]: return f"({A_(a)} * {zf(2)} ^ 2)"
    if (a, b, c) == (1, 3, 3): return f"({A_(1)} * {zf(3)} ^ 2)"
    return f"({A_(a)} * {A_(b)} * {A_(c)})"

def mono_nonneg(name, zf):
    if name.startswith("Kraw_"): return f"sq_nonneg ({zf(int(name[-1]))})"
    a, b, c = map(int, name.split("_")[2])
    if (a, b, c) in [(1, 2, 2), (0, 2, 2), (2, 2, 2)]: return f"mul_nonneg (abs_nonneg ({zf(a)})) (sq_nonneg ({zf(2)}))"
    if (a, b, c) == (1, 3, 3): return f"mul_nonneg (abs_nonneg ({zf(1)})) (sq_nonneg ({zf(3)}))"
    return f"mul_nonneg (mul_nonneg (abs_nonneg ({zf(a)})) (abs_nonneg ({zf(b)}))) (abs_nonneg ({zf(c)}))"

def mono_hint(name):
    if name.startswith("Kraw_"): return None
    a, b, c = map(int, name.split("_")[2])
    if (a, b, c) in [(1, 2, 2), (0, 2, 2), (2, 2, 2)]: sq, x = 2, a
    elif (a, b, c) == (1, 3, 3): sq, x = 3, 1
    else: return None
    return f"(show |z {x}| * |z {sq}| * |z {sq}| = {mono(name, lambda k: f'z {k}')} by rw [mul_assoc, ← sq, sq_abs])"

zv = lambda k: f"z {k}"
alg = []; Qs = {}; irm_all = {}
for j in range(3):
    signed = defaultdict(Fr)
    for i in range(3):
        for c, m, r, ab in cz[(j, i)]: signed[(m, i, r, ab)] += c
    Q = {m: [(c, i, r, ab) for (mm, i, r, ab), c in sorted(signed.items()) if mm == m and c != 0] for m in (1, 2, 3)}
    Qs[j] = Q
    irm = {m: sorted({(i, r) for (_, i, r, _) in Q[m]}) for m in (1, 2, 3)}
    irs = sorted({x for m in irm for x in irm[m]}); irm_all[j] = irs
    def ap(i, r):
        p = A[(i, r)]
        return " + ".join([q(p.get((), 0))] + [f"{q(v)} * |z {k[0]}|" for k, v in sorted(p.items()) if k != ()])
    Bm = {m: [(n, cp[n][m]) for n in CLS[j] if m in cp[n]] for m in (1, 2, 3)}
    qex = lambda m: " + ".join(f"{q(c)} * a {i} {r} * z {ab[0]} * z {ab[1]}" for c, i, r, ab in Q[m]) or "0"
    bex = lambda m: " + ".join(f"{q(l)} * {mono(n, zv)}" for n, l in Bm[m]) or "0"
    for m in (1, 2, 3):
        hyp = " ".join(f"(h{i}{r} : |a {i} {r}| ≤ {ap(i, r)})" for (i, r) in irm[m])
        L = [f"theorem absQI_{j}_{m} {{a : ℕ → ℕ → ℝ}} {{z : ℕ → ℝ}} {hyp} :\n    |{qex(m)}| ≤ {bex(m)} := by"]
        for n, (c, i, r, ab) in enumerate(Q[m]):
            L.append(f"  obtain ⟨l{n}, u{n}⟩ := {'tlP' if c > 0 else 'tlN'} {q(abs(c))} (by norm_num) (z {ab[0]}) (z {ab[1]}) h{i}{r}")
        for (x, y) in sorted({ab for (_, _, _, ab) in Q[m] if ab[0] != ab[1]}): L.append(f"  have y{x}{y} := young (z {x}) (z {y})")
        for k in sorted({k for (_, _, _, ab) in Q[m] for k in ab}): L.append(f"  have s{k} := sq_abs (z {k})")
        hints = []
        for n, _ in Bm[m]:
            hints.append(mono_nonneg(n, zv)); h = mono_hint(n)
            if h: hints.append(h)
        L.append(f"  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [{', '.join(hints)}]")
        alg.append("\n".join(L) + "\n")
    # class-grouped RHS
    def kex(n, rf):
        return " + ".join(f"{q(c)} * |{rf(m)}|" for m, c in sorted(cp[n].items()))
    G = " + ".join(f"({kex(n, lambda m: f'r{m}')}) * {mono(n, zv)}" for n in CLS[j])
    hyps = " ".join(f"(h{i}{r} : |a {i} {r}| ≤ {ap(i, r)})" for (i, r) in irs)
    terms = [f"({kex(n, lambda m: f'r{m}')}) * {mono(n, zv)}" for n in CLS[j]]
    nn = "\n".join(f"  have t{n} : 0 ≤ {tm} := by positivity" for n, tm in enumerate(terms))
    alg.append(f"theorem GI_nonneg_{j} (r1 r2 r3 : ℝ) (z : ℕ → ℝ) : 0 ≤ {G} := by\n{nn}\n  linarith\n")
    alg.append(f"theorem lvlAlgI_{j} {{e Θ r1 r2 r3 : ℝ}} {{X z : ℕ → ℝ}} {{a : ℕ → ℕ → ℝ}} (he : 0 ≤ e) (hΘ : 0 ≤ Θ)\n"
               f"    (hX0 : X 0 = 0) (hX1 : X 1 = Θ * r1) (hX2 : X 2 = Θ * r2) (hX3 : X 3 = Θ * r3)\n    {hyps} :\n"
               f"    czSum {j} e X a z ≤ e * Θ * ({G}) := by\n"
               f"  have hid : czSum {j} e X a z = e * Θ * (r1 * ({qex(1)}) + r2 * ({qex(2)}) + r3 * ({qex(3)})) := by\n"
               f"    simp only [czSum, SA.D1.Div.CZ_{j}_0, SA.D1.Div.CZ_{j}_1, SA.D1.Div.CZ_{j}_2, hX0, hX1, hX2, hX3]; ring\n"
               f"  rw [hid]\n  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg he hΘ)\n"
               + "".join(f"  have q{m} := rq_le (absQI_{j}_{m} (a := a) (z := z) {' '.join(f'h{i}{r}' for (i, r) in irm[m])}) r{m}\n" for m in (1, 2, 3))
               + "  linarith\n")
open(os.path.join(D, "..", "out", "inner_alg.lean.txt"), "w").write("\n".join(alg))

# glue: aLitR
out = []
for k in range(5):
    out.append(f"theorem far{k} (hN : NumUHair QHair) : QHair.Fa_{k}_ramp ≤ {q(Fa[k])} :=\n  hN.Fa_{k}_ramp.trans_eq (by norm_num)")
    out.append(f"theorem fbr{k} (hN : NumUHair QHair) : QHair.Fb_{k}_ramp ≤ {q(Fb[k])} :=\n  hN.Fb_{k}_ramp.trans_eq (by norm_num)")
for (i, r) in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]:
    p = A[(i, r)]
    rhs = [q(p.get((), 0))] + [f"{q(v)} * |zU B {kk[0]} t s|" for kk, v in sorted(p.items()) if kk != ()]
    hints = [f"mul_le_mul_of_nonneg_right ({f}{k} hN) (abs_nonneg (zU B {x} t s))" for k in range(5) for x in (2, 3) for f in ("far", "fbr")]
    fl = ", ".join([f"far{k} hN" for k in range(5)] + [f"fbr{k} hN" for k in range(5)])
    simps = ["FaRampLit"] + (["FbRampLit"] if i < 2 else []) + ([] if (i == 2 and r < 2) else ["pExp"])
    out.append(f"theorem aLitR_{i}_{r} {{B : BSData}} {{t s : ℝ}} {{I : Set ℝ}} (hN : NumUHair QHair)\n"
               f"    (H : AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit) :\n"
               f"    |aJ B t {i} {r} s| ≤ {' + '.join(rhs)} := by\n"
               f"  have h := aJ_{i}_{r}_le H\n  simp only [{', '.join(simps)}] at h\n"
               f"  linarith [{fl},\n    {', '.join(hints)}]\n")
open(os.path.join(D, "..", "out", "inner_glue.lean.txt"), "w").write("\n\n".join(out))

# per-level pointwise proof body (after the common prefix in the main theorem)
FOLD = {"Kz_1_012": ("fold3", 0, "Z0"), "Kz_1_112": ("fold3", 1, "M1"), "Kz_1_113": ("fold3", 1, "M1"),
        "Kz_1_122": ("fold2", 1, "M1"), "Kz_2_022": ("fold2", 0, "Z0"), "Kz_2_023": ("fold3", 0, "Z0"),
        "Kz_2_122": ("fold2", 1, "M1"), "Kz_2_123": ("fold3", 1, "M1"), "Kz_2_133": ("fold2", 1, "M1")}
KF = {0: ["00", "01"], 1: ["10", "11", "12", "13"], 2: ["20", "21", "22", "23"]}
ZU = lambda k: f"zU B {k} t s"
lv = {}
for j in range(3):
    L = []
    L.append(f"    have lvl := lvlAlgI_{j} (X := fun m => XIn B ρ t m s) (a := fun i r => aJ B t i r s) (z := fun k => zU B k t s)"
             f" he hΘ hX0 hX1 hX2 hX3 {' '.join(f'a{i}{r}' for (i, r) in irm_all[j])}")
    for n in CLS[j]:
        Y = f"lit_Ynext_{j}" if n == f"Kraw_{j}{j}" else "0"
        L.append(f"    have k{n} := hQ.{n} (s, w, gU) hmem")
        L.append(f"    simp only [kK, kerK, comps_{n}, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at k{n}")
        L.append(f"    norm_num at k{n}")
        L.append(f"    have p{n} := mul_le_mul_of_nonneg_right k{n} ({mono_nonneg(n, ZU)})")
        if n in FOLD:
            f, x, c = FOLD[n]
            cc = "(11 / 100 : ℝ)" if c == "Z0" else "(267 / 500 : ℝ)"
            hz = "hz0" if x == 0 else "hz1"
            L.append(f"    have n{n} : 0 ≤ QHair.{n} := le_trans (by positivity) k{n}")
            a, b, cidx = map(int, n.split("_")[2])
            if f == "fold3":
                ys = [k for k in (a, b, cidx)]; ys.remove(x)
                L.append(f"    have f{n} := mul_le_mul_of_nonneg_left (fold3 (y := zU B {ys[0]} t s) (w := zU B {ys[1]} t s) {hz}) n{n}")
            else:
                yk = 3 if n.endswith("133") else 2
                L.append(f"    have f{n} := mul_le_mul_of_nonneg_left (fold2 (y := zU B {yk} t s) {hz}) n{n}")
    for kk in KF[j]:
        L.append(f"    have K{kk} := Kf_{kk}_le hN")
        sim = {"00": [], "01": [], "10": [], "13": ["M1zU"], "20": [], "21": []}.get(kk, ["Z0ramp", "M1zU"])
        L.append(f"    simp only [{', '.join([f'Kf_{kk}'] + sim)}] at K{kk}")
        L.append(f"    have P{kk} := mul_le_mul_of_nonneg_right K{kk} (sq_nonneg (zU B {kk[1]} t s))")
    if j == 2:
        L.append("    have hce := hQ.C_eta (s, w, gU) hmem")
        L.append("    simp only [kCeta] at hce")
        L.append("    have m222 : 0 ≤ |zU B 2 t s| * zU B 2 t s ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)")
        L.append("    have m223 : 0 ≤ |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s| := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)")
        L.append("    have hW : (0 : ℝ) ≤ lit_W33 / 3 := by norm_num [lit_W33]")
        L.append("    have pce := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hce hW) m222")
        L.append("    have c33 := mul_le_mul_of_nonneg_right (c33_arith hN) m222")
        L.append("    have hc223 : QHair.Kz_2_223 ≤ lit_c223 := (hN.Kz_2_223).trans (by norm_num [lit_c223])")
        L.append("    have c223 := mul_le_mul_of_nonneg_right hc223 m223")
        L.append("    have e3 : |zU B 2 t s| ^ 3 = |zU B 2 t s| * zU B 2 t s ^ 2 := by rw [← sq_abs (zU B 2 t s)]; ring")
        L.append("    have e223 : zU B 2 t s ^ 2 * |zU B 3 t s| = |zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s| := by rw [← sq_abs (zU B 2 t s)]; ring")
    L.append(f"    have br : BR_{j} ≤ RR_{j} := by")
    lv[j] = L
import json
json.dump({str(j): "\n".join(lv[j]) for j in lv}, open(os.path.join(D, "..", "out", "inner_pt_bodies.json"), "w"), indent=1)
print("ok", irm_all)
