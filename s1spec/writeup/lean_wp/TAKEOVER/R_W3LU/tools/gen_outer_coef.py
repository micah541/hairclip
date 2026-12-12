#!/usr/bin/env python3
"""Generate the algebra part of PUOuterCoef.lean (levels 0..2) from the Lean CZ tables, the PUAJets majorants at the
NumUHair base literals, and the NumUOuter comps.  Exact rationals; same route as pre_outer.py (which must PASS)."""
import os, sys
from fractions import Fraction as Fr
from collections import defaultdict
sys.path.insert(0, os.path.dirname(__file__))
import importlib.util
spec = importlib.util.spec_from_file_location("pre", os.path.join(os.path.dirname(__file__), "pre_outer.py"))
src = open(os.path.join(os.path.dirname(__file__), "pre_outer.py")).read().replace("\nmain()\n", "\n")
pre = {"__file__": os.path.join(os.path.dirname(os.path.abspath(__file__)), "pre_outer.py")}; exec(compile(src, "pre_outer.py", "exec"), pre)

def q(x):
    x = Fr(x)
    if x.denominator == 1: return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"

def zabs(k): return f"|z {k}|"

def apoly(poly):
    terms = []
    c0 = poly.get((), Fr(0))
    terms.append(q(c0))
    for k, v in sorted(poly.items()):
        if k == (): continue
        assert len(k) == 1 and v >= 0
        terms.append(f"{q(v)} * {zabs(k[0])}")
    return " + ".join(terms)

def mono_rhs(name):
    # monomial as written in coefRhs
    if name.startswith("Ko_"):
        k = int(name[-1]); return f"z {k} ^ 2"
    key = name.split("_")[2]; a, b, c = map(int, key)
    if (a, b, c) in [(1, 2, 2), (0, 2, 2)]: return f"(|z {a}| * z 2 ^ 2)"
    if (a, b, c) == (2, 2, 2): return "(|z 2| * z 2 ^ 2)"
    if (a, b, c) == (1, 3, 3): return "(|z 1| * z 3 ^ 2)"
    if (a, b, c) == (2, 2, 3): return "(|z 2| * |z 2| * |z 3|)"
    return f"(|z {a}| * |z {b}| * |z {c}|)"

def mono_nonneg(name):
    if name.startswith("Ko_"): return f"sq_nonneg (z {int(name[-1])})"
    m = mono_rhs(name)
    key = name.split("_")[2]; a, b, c = map(int, key)
    if "^ 2" in m:
        x = a if (a, b, c) != (2, 2, 2) else 2
        sq = 3 if (a, b, c) == (1, 3, 3) else 2
        return f"mul_nonneg (abs_nonneg (z {x})) (sq_nonneg (z {sq}))"
    return f"mul_nonneg (mul_nonneg (abs_nonneg (z {a})) (abs_nonneg (z {b}))) (abs_nonneg (z {c}))"

def mono_hint(name):
    """equation 'product of |z| (as produced by the term bounds) = coefRhs form' for cubic classes with a square."""
    if name.startswith("Ko_"): return None
    key = name.split("_")[2]; a, b, c = map(int, key)
    m = mono_rhs(name)
    if "^ 2" not in m: return None
    sq = 2 if (a, b, c) != (1, 3, 3) else 3
    lhs = f"|z {a}| * |z {sq}| * |z {sq}|"
    return f"(show {lhs} = {m} by rw [mul_assoc, ← sq, sq_abs])"

def main():
    cz = pre["load_cz"](); Fa, Fb = pre["lits"](); cp = pre["comps"](); A = pre["ajet"](Fa, Fb)
    KEYS = pre["KEYS"]
    out = []
    used_ir = {}
    for j in range(3):
        signed = defaultdict(Fr)
        for i in range(3):
            for c, m, r, ab in cz[(j, i)]:
                signed[(m, i, r, ab)] += c
        Q = {m: [(c, i, r, ab) for (mm, i, r, ab), c in sorted(signed.items()) if mm == m and c != 0] for m in (1, 2, 3)}
        irs = sorted({(i, r) for m in Q for (_, i, r, _) in Q[m]})
        used_ir[j] = irs
        # B_m from literal comps restricted to coefRhs classes
        Bm = {}
        for m in (1, 2, 3):
            parts = []
            for name in KEYS[j]:
                lit = cp[name].get(m)
                if lit is not None: parts.append((name, lit))
            Bm[m] = parts
        def qexpr(m):
            if not Q[m]: return "0"
            return " + ".join(f"{q(c)} * a {i} {r} * z {ab[0]} * z {ab[1]}" for c, i, r, ab in Q[m])
        def bexpr(m):
            if not Bm[m]: return "0"
            return " + ".join(f"{q(l)} * {mono_rhs(n)}" for n, l in Bm[m])
        hyps = " ".join(f"(h{i}{r} : |a {i} {r}| ≤ {apoly(A[(i, r)])})" for (i, r) in irs)
        # lemma |Q_m| <= B_m
        irm = {m: sorted({(i, r) for (_, i, r, _) in Q[m]}) for m in (1, 2, 3)}
        for m in (1, 2, 3):
            hypm = " ".join(f"(h{i}{r} : |a {i} {r}| ≤ {apoly(A[(i, r)])})" for (i, r) in irm[m])
            out.append(f"theorem absQ_{j}_{m} {{a : ℕ → ℕ → ℝ}} {{z : ℕ → ℝ}} {hypm} :\n    |{qexpr(m)}| ≤ {bexpr(m)} := by")
            lines = []
            for n, (c, i, r, ab) in enumerate(Q[m]):
                lem = "tlP" if c > 0 else "tlN"
                lines.append(f"  obtain ⟨l{n}, u{n}⟩ := {lem} {q(abs(c))} (by norm_num) (z {ab[0]}) (z {ab[1]}) h{i}{r}")
            pairs = sorted({(ab[0], ab[1]) for (_, _, _, ab) in Q[m] if ab[0] != ab[1]})
            ks = sorted({k for (_, _, _, ab) in Q[m] for k in ab})
            for (x, y) in pairs: lines.append(f"  have y{x}{y} := young (z {x}) (z {y})")
            for k in ks: lines.append(f"  have s{k} := sq_abs (z {k})")
            hint_terms = []
            for n, l in Bm[m]:
                hint_terms.append(mono_nonneg(n))
                h = mono_hint(n)
                if h: hint_terms.append(h)
            nn = ", ".join(hint_terms)
            lines.append(f"  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [{nn}, abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]" if False else
                         f"  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [{nn}]")
            out.append("\n".join(lines) + "\n")
        # level lemma
        out.append(f"theorem lvlAlg_{j} {{e Θ r1 r2 r3 : ℝ}} {{X z : ℕ → ℝ}} {{a : ℕ → ℕ → ℝ}} (he : 0 ≤ e) (hΘ : 0 ≤ Θ)\n"
                   f"    (hX0 : X 0 = 0) (hX1 : X 1 = Θ * r1) (hX2 : X 2 = Θ * r2) (hX3 : X 3 = Θ * r3)\n    {hyps} :\n"
                   f"    czSum {j} e X a z ≤ e * Θ * (|r1| * ({bexpr(1)}) + |r2| * ({bexpr(2)}) + |r3| * ({bexpr(3)})) := by\n"
                   f"  have hid : czSum {j} e X a z = e * Θ * (r1 * ({qexpr(1)}) + r2 * ({qexpr(2)}) + r3 * ({qexpr(3)})) := by\n"
                   f"    simp only [czSum, SA.D1.Div.CZ_{j}_0, SA.D1.Div.CZ_{j}_1, SA.D1.Div.CZ_{j}_2, hX0, hX1, hX2, hX3]; ring\n"
                   f"  rw [hid]\n"
                   f"  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg he hΘ)\n"
                   + "".join(f"  have q{m} := rq_le (absQ_{j}_{m} (a := a) (z := z) {' '.join(f'h{i}{r}' for (i, r) in irm[m])}) r{m}\n" for m in (1, 2, 3))
                   + "  linarith\n")
    print("-- used (i,r):", used_ir, file=sys.stderr)
    open(os.path.join(os.path.dirname(__file__), "..", "out", "outer_alg.lean.txt"), "w").write("\n".join(out))
    import json
    json.dump({str(k): v for k, v in used_ir.items()}, open(os.path.join(os.path.dirname(__file__), "..", "out", "outer_used_ir.json"), "w"))

main()
