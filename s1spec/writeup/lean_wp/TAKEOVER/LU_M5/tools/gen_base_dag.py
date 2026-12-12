#!/usr/bin/env python3
"""Generate CWFlow/Hairclip/LemmaU/PUBaseDag.lean (M5 N4a):
Links PUBaseAlg.cB_j_i (and QOuterDelta.footwOut1/2) at the true sups to QHGhat DAG nodes PE.eval xBaseG g<N>,
and proves PE.eval xBaseG E_* <= lit_* from QLink QHair.
"""
import json
import re
import random
from pathlib import Path
from fractions import Fraction as Fr

REPO = Path(__file__).resolve().parents[6]
LEAN_LU = REPO / "lean" / "CWFlow" / "Hairclip" / "LemmaU"
OUT_LEAN = LEAN_LU / "PUBaseDag.lean"
BASE_ITEMS = REPO / "s1spec" / "writeup" / "lean_wp" / "TAKEOVER" / "LU_M5" / "out" / "base_items.json"

P_EXP = Fr(5123, 5000)


def parse_pe_defs(src: str, prefix: str):
    pat = re.compile(rf"^def ({prefix}\d+) : PE := (.+)$", re.M)
    return {m.group(1): m.group(2).strip() for m in pat.finditer(src)}


def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        nv = r.get(k, Fr(0)) + v
        if nv:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def pmul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2))
            nv = r.get(k, Fr(0)) + v1 * v2
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
    return r


def make_poly_eval(nodes: dict, prefix: str):
    memo = {}
    def pev(expr: str):
        if expr in memo:
            return memo[expr]
        if expr in nodes:
            r = pev(nodes[expr])
            memo[expr] = r
            return r
        m = re.match(r"^\.v (\d+)$", expr)
        if m:
            return {(int(m.group(1)),): Fr(1)}
        m = re.match(r"^\.c (\d+) (\d+)$", expr)
        if m:
            c = Fr(int(m.group(1)), int(m.group(2)))
            return {(): c} if c else {}
        m = re.match(rf"^\.(add|mul) (\(.+?\)|{prefix}\d+) (\(.+?\)|{prefix}\d+)$", expr)
        if m:
            op, a, b = m.groups()
            a = a[1:-1] if a.startswith("(") else a
            b = b[1:-1] if b.startswith("(") else b
            return padd(pev(a), pev(b)) if op == "add" else pmul(pev(a), pev(b))
        raise ValueError(f"Unrecognized PE expr: {expr}")
    return pev


def fmt_rat(fr: Fr) -> str:
    if fr.denominator == 1:
        return f"({fr.numerator} : ℝ)"
    return f"({fr.numerator} / {fr.denominator} : ℝ)"


def fmt_var_g(idx: int) -> str:
    if 0 <= idx <= 8:
        return f"BA.FaT {idx}"
    if 9 <= idx <= 17:
        return f"BA.FbT {idx - 9}"
    if 18 <= idx <= 20:
        return f"BA.GT {idx - 17}"
    if idx == 21:
        return "BW.kapT"
    if idx == 22:
        return "BW.kap2T"
    if idx == 24:
        return "chipO"
    raise ValueError(f"Unexpected var idx in G: {idx}")


def fmt_var_o(idx: int) -> str:
    return f"xBaseO {idx}"


def fmt_poly(poly: dict, var_fn) -> str:
    if not poly:
        return "(0 : ℝ)"
    terms = []
    for k in sorted(poly.keys()):
        c = poly[k]
        if not k:
            terms.append(fmt_rat(c))
        else:
            factors = [fmt_rat(c)] if c != 1 else []
            factors.extend(var_fn(idx) for idx in k)
            terms.append(" * ".join(factors))
    return " + ".join(terms)


def eval_coef(s: str, xv_frac) -> Fr:
    s = s.replace(" : ℝ", "").replace("^", "**")
    s = re.sub(r"\((\d+) / (\d+)\)", r"Fr(\1,\2)", s)
    s = re.sub(r"\((\d+)\)", r"Fr(\1)", s)
    s = re.sub(r"Fa (\d+)", r"Fa[\1]", s)
    s = re.sub(r"Fb (\d+)", r"Fb[\1]", s)
    env = {"Fr": Fr, "Fa": xv_frac[0:9], "Fb": xv_frac[9:18],
           "G1": xv_frac[18], "G2": xv_frac[19], "G3": xv_frac[20], "pExp": P_EXP}
    return eval(s, {"__builtins__": {}}, env)


def eval_poly_at(poly: dict, xv_frac) -> Fr:
    acc = Fr(0)
    for k, v in poly.items():
        t = v
        for idx in k:
            t *= xv_frac[idx]
        acc += t
    return acc


def topo_closure(roots, deps):
    order = []
    seen = set()
    def dfs(u):
        if u in seen:
            return
        seen.add(u)
        for v in deps[u]:
            dfs(v)
        order.append(u)
    for r in roots:
        dfs(r)
    return order


def main():
    qg_src = (LEAN_LU / "QHGhat.lean").read_text(encoding="utf-8")
    qo_src = (LEAN_LU / "QHOuter.lean").read_text(encoding="utf-8")
    g_nodes = parse_pe_defs(qg_src, "g")
    o_nodes = parse_pe_defs(qo_src, "o")
    g_deps = {k: re.findall(r"\bg\d+\b", v) for k, v in g_nodes.items()}
    o_deps = {k: re.findall(r"\bo\d+\b", v) for k, v in o_nodes.items()}

    pev_g = make_poly_eval(g_nodes, "g")
    pev_o = make_poly_eval(o_nodes, "o")

    random.seed(42)
    xv = [Fr(random.randint(1, 99), random.randint(1, 37)) for _ in range(25)]
    val_to_g = {}
    for g in g_nodes:
        val_to_g.setdefault(eval_poly_at(pev_g(g), xv), []).append(g)

    items = json.loads(BASE_ITEMS.read_text(encoding="utf-8"))
    cb_map = {}  # (j, i) -> g_name
    for j_str in ["0", "1", "2"]:
        j = int(j_str)
        for i, it in enumerate(items[j_str]):
            v = eval_coef(it["coef"], xv)
            hits = val_to_g[v]
            assert len(hits) == 1, f"Ambiguous or missing match for ({j},{i}): {hits}"
            cb_map[(j, i)] = hits[0]

    g_roots = sorted(set(cb_map.values()), key=lambda s: int(s[1:]))
    g_order = topo_closure(g_roots, g_deps)
    # Needed for footwOut1 (o2141) and footwOut2 (o2216) and W33Out (o2198)
    o_roots = ["o2141", "o2198", "o2216"]
    o_order = topo_closure(o_roots, o_deps)

    # Extract literals from QHGhat xLit
    xlit_matches = re.findall(r"^\s*\| (\d+) => (.+)$", qg_src.split("def xLit")[1].split("theorem etap_le")[0], re.M)
    assert len(xlit_matches) == 25, len(xlit_matches)

    # Also read QLink QHair bounds mapping for 0..22:
    lines = []
    a = lines.append
    a("import CWFlow.Hairclip.LemmaU.PUBaseW33")
    a("import CWFlow.Hairclip.LemmaU.PUBaseWt")
    a("import CWFlow.Hairclip.LemmaU.QHGhat")
    a("import CWFlow.Hairclip.LemmaU.QOuterDelta")
    a("")
    a("/-!")
    a("# Lemma U, unit M5 (9/n): connecting true-sup coefficients to the `QHGhat` / `QHOuter` DAGs (`PUBaseDag`)")
    a("")
    a("GENERATED by `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/tools/gen_base_dag.py`. Do not edit by hand.")
    a("Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`.")
    a("")
    a("* `xBaseG`: the 25-input vector of `QHGhat` at the true sups (`FaT`, `FbT`, `GT 1..3`, `kapT`, `kap2T`, `etap`, `chipO`).")
    a("* `xBaseG_bnd`, `eval_xBaseG_mono`, and the 12 `*_true_le_lit` inequalities from `QLink QHair`.")
    a("* All 37 `cB_j_i_eq` identities: each `PUBaseAlg.cB_j_i` at `(FaT, FbT, GT 1..3)` equals `PE.eval xBaseG g<N>`.")
    a("* `footwOut1_eq`, `footwOut2_eq`: exact match with `QOuterDelta.footwOut1`, `QOuterDelta.footwOut2`.")
    a("-/")
    a("")
    a("open Set Real")
    a("")
    a("noncomputable section")
    a("")
    a("namespace CWFlow.Hairclip.Step3.LemmaU.PU.BD")
    a("")
    a("open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair")
    a("  CWFlow.Hairclip.Step3.LemmaU.PU")
    a("")
    a("/-! ### The true `QHGhat` input vector `xBaseG` and its literal bound -/")
    a("")
    a("/-- The 25-input vector of `QHGhat` evaluated at the true sups. -/")
    a("def xBaseG : ℕ → ℝ")
    for idx in range(9):
        a(f"  | {idx} => BA.FaT {idx}")
    for idx in range(9):
        a(f"  | {idx + 9} => BA.FbT {idx}")
    a("  | 18 => BA.GT 1")
    a("  | 19 => BA.GT 2")
    a("  | 20 => BA.GT 3")
    a("  | 21 => BW.kapT")
    a("  | 22 => BW.kap2T")
    a("  | 23 => (15 / 8) / Real.log 2")
    a("  | 24 => chipO")
    a("  | _ => 0")
    a("")

    for idx in range(9):
        a(f"theorem xBaseG_bnd_{idx} (hQ : QLink QHair) : 0 ≤ xBaseG {idx} ∧ xBaseG {idx} ≤ xLit {idx} := by")
        a(f"  have hb := supOn_bnd hQ.Fa_{idx}_base (icc_nonempty (by norm_num)) (fun _ => abs_nonneg _)")
        a(f"  simpa only [xBaseG, BA.FaT, xLit] using ⟨hb.1, hb.2.trans (by norm_num [QHair])⟩")
    for idx in range(9):
        a(f"theorem xBaseG_bnd_{idx + 9} (hQ : QLink QHair) : 0 ≤ xBaseG {idx + 9} ∧ xBaseG {idx + 9} ≤ xLit {idx + 9} := by")
        a(f"  have hb := supOn_bnd hQ.Fb_{idx}_base (icc_nonempty (by norm_num)) (fun _ => abs_nonneg _)")
        a(f"  simpa only [xBaseG, BA.FbT, xLit] using ⟨hb.1, hb.2.trans (by norm_num [QHair])⟩")
    for m, qf in [(18, "G1_Theta_phi"), (19, "G2_Theta_phi"), (20, "G3_Theta_phi"), (21, "kap_Theta_phi"), (22, "kap2_Theta_phi")]:
        a(f"theorem xBaseG_bnd_{m} (hQ : QLink QHair) : 0 ≤ xBaseG {m} ∧ xBaseG {m} ≤ xLit {m} := by")
        nonneg_pf = "(fun _ => le_max_left _ _)" if m == 22 else "(fun _ => abs_nonneg _)"
        a(f"  have hb := supOn_bnd hQ.{qf} wtDom_nonempty {nonneg_pf}")
        base_def = "BA.GT" if m <= 20 else ("BW.kapT" if m == 21 else "BW.kap2T")
        a(f"  simpa only [xBaseG, {base_def}, xLit] using ⟨hb.1, hb.2.trans (by norm_num [QHair])⟩")
    a("theorem xBaseG_bnd_23 : 0 ≤ xBaseG 23 ∧ xBaseG 23 ≤ xLit 23 := by")
    a("  have hl2 : 0 < Real.log 2 := by have := Real.log_two_gt_d9; linarith")
    a("  simpa only [xBaseG] using ⟨div_nonneg (by norm_num) hl2.le, etap_le⟩")
    a("theorem xBaseG_bnd_24 (hQ : QLink QHair) : 0 ≤ xBaseG 24 ∧ xBaseG 24 ≤ xLit 24 := by")
    a("  simpa only [xBaseG, chipO] using ⟨div_nonneg (by norm_num) ell1_pos.le, chip_le (ell1_lo_of hQ)⟩")
    a("")
    a("theorem xBaseG_bnd (hQ : QLink QHair) (i : ℕ) : 0 ≤ xBaseG i ∧ xBaseG i ≤ xLit i := by")
    a("  rcases Nat.lt_or_ge i 25 with hi | hi")
    a("  · interval_cases i")
    bnds = [f"xBaseG_bnd_{i} hQ" if i != 23 else "xBaseG_bnd_23" for i in range(25)]
    a("    exacts [" + ", ".join(bnds) + "]")
    a("  · have hx : xBaseG i = 0 := by unfold xBaseG; split <;> first | omega | rfl")
    a("    have hl : xLit i = 0 := by unfold xLit; split <;> first | omega | rfl")
    a("    rw [hx, hl]; exact ⟨le_rfl, le_rfl⟩")
    a("")
    a("theorem eval_xBaseG_nonneg (hQ : QLink QHair) (e : PE) : 0 ≤ PE.eval xBaseG e :=")
    a("  PE.eval_nonneg (fun i => (xBaseG_bnd hQ i).1) e")
    a("")
    a("theorem eval_xBaseG_mono (hQ : QLink QHair) (e : PE) : PE.eval xBaseG e ≤ PE.eval xLit e :=")
    a("  PE.eval_mono (fun i => (xBaseG_bnd hQ i).1) (fun i => (xBaseG_bnd hQ i).2) e")
    a("")
    le_lit_pairs = [
        ("Ghat_00", "E_Ghat_00", "lit_Ghat_00", "Ghat_00_le_lit"),
        ("Ynext_0", "E_Ynext_0", "lit_Ynext_0", "Ynext_0_le_lit"),
        ("Ghat_10", "E_Ghat_10", "lit_Ghat_10", "Ghat_10_le_lit"),
        ("Ghat_11", "E_Ghat_11", "lit_Ghat_11", "Ghat_11_le_lit"),
        ("Ynext_1", "E_Ynext_1", "lit_Ynext_1", "Ynext_1_le_lit"),
        ("footw_1", "E_footw_1", "lit_footw_1", "footw_1_le_lit"),
        ("Ghat_20", "E_Ghat_20", "lit_Ghat_20", "Ghat_20_le_lit"),
        ("Ghat_21", "E_Ghat_21", "lit_Ghat_21", "lit_Ghat_21", "Ghat_21_le_lit"),
        ("Ghat_22", "E_Ghat_22", "lit_Ghat_22", "Ghat_22_le_lit"),
        ("Ynext_2", "E_Ynext_2", "lit_Ynext_2", "Ynext_2_le_lit"),
        ("footw_2", "E_footw_2", "lit_footw_2", "footw_2_le_lit"),
        ("W33", "E_W33", "lit_W33", "W33_le_lit"),
    ]
    # fix typo in tuple 7 above
    le_lit_pairs = [
        ("Ghat_00", "E_Ghat_00", "lit_Ghat_00", "Ghat_00_le_lit"),
        ("Ynext_0", "E_Ynext_0", "lit_Ynext_0", "Ynext_0_le_lit"),
        ("Ghat_10", "E_Ghat_10", "lit_Ghat_10", "Ghat_10_le_lit"),
        ("Ghat_11", "E_Ghat_11", "lit_Ghat_11", "Ghat_11_le_lit"),
        ("Ynext_1", "E_Ynext_1", "lit_Ynext_1", "Ynext_1_le_lit"),
        ("footw_1", "E_footw_1", "lit_footw_1", "footw_1_le_lit"),
        ("Ghat_20", "E_Ghat_20", "lit_Ghat_20", "Ghat_20_le_lit"),
        ("Ghat_21", "E_Ghat_21", "lit_Ghat_21", "Ghat_21_le_lit"),
        ("Ghat_22", "E_Ghat_22", "lit_Ghat_22", "Ghat_22_le_lit"),
        ("Ynext_2", "E_Ynext_2", "lit_Ynext_2", "Ynext_2_le_lit"),
        ("footw_2", "E_footw_2", "lit_footw_2", "footw_2_le_lit"),
        ("W33", "E_W33", "lit_W33", "W33_le_lit"),
    ]
    for nm, expr, lit, thm in le_lit_pairs:
        a(f"theorem {nm}_true_le_lit (hQ : QLink QHair) : PE.eval xBaseG {expr} ≤ {lit} :=")
        a(f"  (eval_xBaseG_mono hQ {expr}).trans {thm}")
    a("")

    a("/-! ### Bottom-up polynomial forms of the `QHGhat` `cB` nodes at `xBaseG` -/")
    a("")
    def exact_lhs(expr_str, rhs_map, var_fn):
        m_add = re.match(r"^\.add (\(.+?\)|[go]\d+) (\(.+?\)|[go]\d+)$", expr_str)
        m_mul = re.match(r"^\.mul (\(.+?\)|[go]\d+) (\(.+?\)|[go]\d+)$", expr_str)
        def arg_str(s):
            s = s[1:-1] if s.startswith("(") else s
            if s in rhs_map:
                return rhs_map[s]
            mv = re.match(r"^\.v (\d+)$", s)
            if mv:
                return var_fn(int(mv.group(1)))
            return None
        if m_add:
            a_s, b_s = arg_str(m_add.group(1)), arg_str(m_add.group(2))
            if a_s is not None and b_s is not None and " + " not in b_s:
                return f"{a_s} + {b_s}"
        if m_mul:
            a_s, b_s = arg_str(m_mul.group(1)), arg_str(m_mul.group(2))
            if a_s is not None and b_s is not None and " + " not in a_s and " + " not in b_s and " * " not in b_s:
                return f"{a_s} * {b_s}"
        return None

    g_rhs_map = {}
    for g in g_order:
        expr = g_nodes[g]
        poly = pev_g(g)
        rhs = fmt_poly(poly, fmt_var_g)
        g_rhs_map[g] = rhs
        children = g_deps[g]
        ev_refs = [f"ev_{c}" for c in children]
        has_var = ".v " in expr
        has_const = ".c " in expr
        simp_list = [g, "PE.eval"] + (["xBaseG"] if has_var else []) + ev_refs
        simp_args = ", ".join(simp_list)
        if re.match(r"^\.mul \(\.c \d+ \d+\) \(\.v \d+\)$", expr):
            tac = f"simp only [{simp_args}]; norm_num"
        elif has_const:
            tac = f"simp only [{simp_args}]; norm_num; ring"
        elif exact_lhs(expr, g_rhs_map, fmt_var_g) == rhs:
            tac = f"simp only [{simp_args}]"
        else:
            tac = f"simp only [{simp_args}]; ring"
        a(f"private theorem ev_{g} : PE.eval xBaseG {g} = {rhs} := by")
        a(f"  {tac}")
    a("")

    a("/-! ### The 37 exact identities `BA.cB_j_i = PE.eval xBaseG g<N>` -/")
    a("")
    for j_str in ["0", "1", "2"]:
        j = int(j_str)
        for i in range(len(items[j_str])):
            g = cb_map[(j, i)]
            a(f"theorem cB_{j}_{i}_eq : BA.cB_{j}_{i} BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) = PE.eval xBaseG {g} := by")
            # Find cq/cp names used inside cB_j_i
            a(f"  rw [ev_{g}]")
            a(f"  simp only [BA.cB_{j}_{i}]")
            # Unfold all cq_* / cp_* inside PUBaseAlg cleanly via unfold-style or let's inspect PUBaseAlg def!
            # Wait: let's extract exact cq_* and cp_* identifiers inside cB_j_i from PUBaseAlg.lean!
    # Actually let's extract exact cq/cp names right from PUBaseAlg.lean!
    pba_src = (LEAN_LU / "PUBaseAlg.lean").read_text(encoding="utf-8").replace("\r\n", "\n")
    cq_defs = {m.group(1): m.group(2) for m in re.finditer(r"^def (cq_\d+_\d+_\d+)\b[^\n]*:= ([^\n]+)", pba_src, re.M)}
    cb_defs = {m.group(1): m.group(2) for m in re.finditer(r"^def (cB_\d+_\d+)\b[^\n]*:=\n(.*?)(?=\n\n|\ndef )", pba_src, re.M | re.S)}

    # Rewrite the cB_*_*_eq loop cleanly:
    # Remove the placeholder lines we just appended
    while lines and not lines[-1].startswith("/-! ### The 37"):
        lines.pop()
    a("")
    for j_str in ["0", "1", "2"]:
        j = int(j_str)
        for i in range(len(items[j_str])):
            g = cb_map[(j, i)]
            cb_name = f"cB_{j}_{i}"
            body = cb_defs[cb_name]
            cqs = re.findall(r"\bcq_\d+_\d+_\d+\b", body)
            cps = []
            for cq in cqs:
                cps.extend(re.findall(r"\bcp_\d+_\d+_\d+\b", cq_defs[cq]))
            unfolds = [f"BA.{cb_name}"] + [f"BA.{x}" for x in cqs] + [f"BA.{x}" for x in cps]
            a(f"theorem {cb_name}_eq : BA.{cb_name} BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) = PE.eval xBaseG {g} := by")
            a(f"  rw [ev_{g}]")
            a(f"  simp only [{', '.join(unfolds)}]")
            a("  norm_num [pExp]; ring")
    a("")

    a("/-! ### Outer foot identities (`QOuterDelta.footwOut1`, `footwOut2`) -/")
    a("")
    o_rhs_map = {}
    for o in o_order:
        expr = o_nodes[o]
        poly = pev_o(o)
        rhs = fmt_poly(poly, fmt_var_o)
        o_rhs_map[o] = rhs
        children = o_deps[o]
        ev_refs = [f"ev_{c}" for c in children]
        has_const = ".c " in expr
        simp_list = [o, "PE.eval"] + ev_refs
        simp_args = ", ".join(simp_list)
        if re.match(r"^\.mul \(\.c \d+ \d+\) \(\.v \d+\)$", expr):
            tac = f"simp only [{simp_args}]; norm_num"
        elif has_const:
            tac = f"simp only [{simp_args}]; norm_num; ring"
        elif exact_lhs(expr, o_rhs_map, fmt_var_o) == rhs:
            tac = f"simp only [{simp_args}]"
        else:
            tac = f"simp only [{simp_args}]; ring"
        a(f"private theorem ev_{o} : PE.eval xBaseO {o} = {rhs} := by")
        a(f"  {tac}")
    a("")
    a("theorem footwOut1_eq :")
    a("    BA.cB_1_5 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) * (52 / 100) * chipO / (1 / 1000) = footwOut1 := by")
    a(f"  rw [cB_1_5_eq, ev_{cb_map[(1, 5)]}]")
    a("  unfold footwOut1 EO_footw_out_1")
    a("  rw [ev_o2141]")
    a("  simp only [xBaseO, BA.FaT, BA.FbT, chipO]; ring")
    a("")
    a("theorem footwOut2_eq :")
    a("    (W33Out * (52 / 100) * chipO) * BW.kapT / (1 / 1000)")
    a("      + (W33Out * (52 / 100) * chipO) ^ 2 / (4 * ((160000 / 167281 : ℝ) / 10))")
    a("      + (BA.cB_2_7 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3)")
    a("          + BA.cB_2_11 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3)")
    a("          + BA.cB_2_18 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3)) * (52 / 100) * chipO / (1 / 1000)")
    a("      = footwOut2 := by")
    a(f"  rw [cB_2_7_eq, ev_{cb_map[(2, 7)]}, cB_2_11_eq, ev_{cb_map[(2, 11)]}, cB_2_18_eq, ev_{cb_map[(2, 18)]}]")
    a("  unfold W33Out EO_W33_out_2 footwOut2 EO_footw_out_2")
    a("  rw [ev_o2198, ev_o2216]")
    a("  simp only [xBaseO, BA.FaT, BA.FbT, BA.GT, BW.kapT, chipO]; ring")
    a("")
    a('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.PU.BD.xBaseG_bnd\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
    a("#guard_msgs in #print axioms xBaseG_bnd")
    a('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.PU.BD.Ghat_22_true_le_lit\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
    a("#guard_msgs in #print axioms Ghat_22_true_le_lit")
    a('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.PU.BD.cB_2_19_eq\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
    a("#guard_msgs in #print axioms cB_2_19_eq")
    a('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.PU.BD.footwOut1_eq\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
    a("#guard_msgs in #print axioms footwOut1_eq")
    a('/-- info: \'CWFlow.Hairclip.Step3.LemmaU.PU.BD.footwOut2_eq\' depends on axioms: [propext, Classical.choice, Quot.sound] -/')
    a("#guard_msgs in #print axioms footwOut2_eq")
    a("")
    a("end CWFlow.Hairclip.Step3.LemmaU.PU.BD")
    OUT_LEAN.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
