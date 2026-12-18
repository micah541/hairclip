#!/usr/bin/env python3
"""
AST Polarity & Composite Certificate Auditor for CWFlow.Hairclip.

Addresses the three AST polarity audit gaps identified in survey_certs_paper §1.3:
  1. Walks elaborated Lean 4.33.1 `Lean.Expr` ASTs (via `certificates/lean_ast_polarity.lean`)
     to check inequality sides, implication/quantifier binder polarity (`->` / `forall`),
     negation (`Not`, `Neg`), decreasing operators (`Inv`, subtraction, `damped`),
     set-interval endpoints (`Set.Icc`, `Set.Ioo`), and sign-aware multiplication/division,
     plus explicitly audits the 5 negated `-c2[0]` rows (`C1/Gamma0Data.lean:23,27`,
     `Cells/Table.lean:32,320,560`).
  2. Connects all `def ... where` struct-field `@cert` rows (`E02C`, `EICs`, `EICt`, `ModC`,
     `SAConsts`, `Cells.Cell`, `Cells.Tail`, `Cells.AlphaEq`) and scalar/table `def` rows
     (`SA/Consts.lean`, `Cells/Table.lean`, `C1/Gamma0Data.lean`, `ModM/FFields.lean`,
     `SAD1/TipCert.lean`) to every downstream consumer `Prop` (`Num*`, `*Arith`, `SAHyp*`,
     `SA_leaf_statement`, `CellsCert`, etc.), checking `assumed` (`+1`) vs `proved` (`-1`)
     role polarity against `@cert` `dir=up|down|exact`.
  3. Independently audits all 8 composite literals in `ModM/Const.lean` (`g13`, `g23`,
     `r0lo`, `r0hi`, `r1lo`, `r1hi`, `g33Llo`, `g33Lhi`) against BOTH operand JSON
     certificates (`lyap_consts2.json` / `psi3ip.json` +- `lem_integrals.json`) in
     256-bit `arb` (`python-flint`, `ctx.prec = 256`) and exact `Fraction`.

Modes:
  python certificates/ast_polarity_audit.py --composite-only
  python certificates/ast_polarity_audit.py --lean-json <ast.json>
  python certificates/ast_polarity_audit.py --run-lean [--save-lean-json <ast.json>]
  python certificates/ast_polarity_audit.py --selftest
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import os
import re
import subprocess
import tempfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any

from flint import arb, ctx

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
HAIRCLIP_DIR = LEAN_DIR / "CWFlow" / "Hairclip"
NUMERICS_TABLE_PY = ROOT / "s1spec" / "writeup" / "lean_plan" / "tools" / "numerics_table.py"
LEAN_AST_SCRIPT = ROOT / "certificates" / "lean_ast_polarity.lean"

# ---------------------------------------------------------------------------
# Import read-only `numerics_table.py` helpers for 100% consistent tag parsing
# ---------------------------------------------------------------------------

def _load_numerics_table():
    spec = importlib.util.spec_from_file_location("numerics_table", NUMERICS_TABLE_PY)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {NUMERICS_TABLE_PY}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


NT = _load_numerics_table()


def all_hairclip_lean_files() -> list[str]:
    return sorted(str(p) for p in HAIRCLIP_DIR.rglob("*.lean"))


def frac_to_arb(fr: Fraction, prec: int = 256) -> arb:
    old = ctx.prec
    ctx.prec = prec
    try:
        return arb(int(fr.numerator)) / arb(int(fr.denominator))
    finally:
        ctx.prec = old


def json_num_text_and_fr(obj: Any, dotted_key: str) -> tuple[str, Fraction]:
    """Walk JSON object along dotted key (matching numerics_table.resolve) and return raw string + ExactFr."""
    val = NT.resolve(obj, dotted_key)
    if isinstance(val, NT.ExactFr):
        return val.text, Fraction(val)
    if isinstance(val, (int, Fraction)):
        return str(val), Fraction(val)
    if isinstance(val, float):
        txt = repr(val)
        return txt, NT.ExactFr(txt)
    if isinstance(val, str):
        return val, NT.ExactFr(val)
    raise TypeError(f"Unsupported value at {dotted_key!r}: {type(val).__name__}")


# ---------------------------------------------------------------------------
# 1. ModM/Const.lean 8 Composite Literals in 256-bit Arb
# ---------------------------------------------------------------------------

MODM_COMPOSITES = [
    ("g13", "s1spec/step3/lyap_consts2.json", "psif3.0", "+", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.1_F", "up", "|⟨f1,f3⟩_ρ| ≤ psif3[0] + SP.1_F"),
    ("g23", "s1spec/step3/lyap_consts2.json", "psif3.1", "+", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.2_F", "up", "|⟨f2,f3⟩_ρ| ≤ psif3[1] + SP.2_F"),
    ("r0lo", "s1spec/step3nl_v4c/psi3ip.json", "psi3_f1.0", "-", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.y_1", "down", "⟨g0,f1⟩_ρ lower end psi3_f1[0] - SP.y_1"),
    ("r0hi", "s1spec/step3nl_v4c/psi3ip.json", "psi3_f1.1", "+", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.y_1", "up", "⟨g0,f1⟩_ρ upper end psi3_f1[1] + SP.y_1"),
    ("r1lo", "s1spec/step3nl_v4c/psi3ip.json", "psi3_f2.0", "-", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.y_2", "down", "⟨g0,f2⟩_ρ lower end psi3_f2[0] - SP.y_2"),
    ("r1hi", "s1spec/step3nl_v4c/psi3ip.json", "psi3_f2.1", "+", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.y_2", "up", "⟨g0,f2⟩_ρ upper end psi3_f2[1] + SP.y_2"),
    ("g33Llo", "s1spec/step3nl_v4c/psi3ip.json", "psi3_f3.0", "-", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.y_F", "down", "⟨g0,f3⟩_ρ lower end psi3_f3[0] - SP.y_F"),
    ("g33Lhi", "s1spec/step3nl_v4c/psi3ip.json", "psi3_f3.1", "+", "s1spec/step3nl_v4c/agent_mod/lemma/lem_integrals.json", "SP.y_F", "up", "⟨g0,f3⟩_ρ upper end psi3_f3[1] + SP.y_F"),
]


def parse_modm_composite_sources() -> tuple[dict[str, dict[str, Any]], dict[str, str]]:
    """Extract `@cert` tag info and `def modC` field literals from `ModM/Const.lean`."""
    path = HAIRCLIP_DIR / "ModM" / "Const.lean"
    tags_by_field: dict[str, dict[str, Any]] = {}
    for lineno, body, _dtxt, field in NT.scan_lean(str(path)):
        clauses, _ = NT.parse_tag(body)
        if clauses and field and field != "?":
            tags_by_field[field] = {
                "line": lineno,
                "clause": clauses[0],
            }

    decl_lits: dict[str, str] = {}
    assign_re = re.compile(r"^\s*([A-Za-z0-9_']+)\s*:=\s*([-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?)\s*$")
    for line in path.read_text(encoding="utf-8").splitlines():
        am = assign_re.match(line)
        if am:
            decl_lits[am.group(1)] = am.group(2)
    return tags_by_field, decl_lits


def audit_modm_composites(
    composites_spec: list[tuple[str, str, str, str, str, str, str, str]] | None = None,
    prec: int = 256,
) -> dict[str, Any]:
    """Verify all 8 composite literals in `ModM/Const.lean` against both operand JSONs in 256-bit `arb`."""
    old_prec = ctx.prec
    ctx.prec = prec
    try:
        spec = composites_spec if composites_spec is not None else MODM_COMPOSITES
        tags_by_field, decl_lits = parse_modm_composite_sources()
        json_cache: dict[str, Any] = {}
        rows: list[dict[str, Any]] = []
        passed = 0
        failed = 0

        for field, f1, k1, op, f2, k2, exp_dir, desc in spec:
            tag_info = tags_by_field.get(field)
            if tag_info is None:
                failed += 1
                rows.append({"field": field, "status": "FAIL", "error": "Missing @cert tag"})
                continue
            clause = tag_info["clause"]
            tag_lit = clause.get("lit")
            tag_dir = clause.get("dir")
            decl_lit = decl_lits.get(field)

            if f1 not in json_cache:
                json_cache[f1] = NT.load_json(str(ROOT / f1))
            if f2 not in json_cache:
                json_cache[f2] = NT.load_json(str(ROOT / f2))

            txt1, fr1 = json_num_text_and_fr(json_cache[f1], k1)
            txt2, fr2 = json_num_text_and_fr(json_cache[f2], k2)
            fr_lit = NT.Fr(tag_lit)
            fr_decl = NT.Fr(decl_lit) if decl_lit is not None else None

            a1 = frac_to_arb(fr1, prec)
            a2 = frac_to_arb(fr2, prec)
            alit = frac_to_arb(fr_lit, prec)

            # 1-ulp of binary64 magnitude for each JSON float operand
            ulp1_fr = NT.ExactFr(repr(math.ulp(float(txt1))))
            ulp2_fr = NT.ExactFr(repr(math.ulp(float(txt2))))
            ulp1_a = frac_to_arb(ulp1_fr, prec)
            ulp2_a = frac_to_arb(ulp2_fr, prec)

            if op == "+":
                target_fr = fr1 + fr2
                target_a = a1 + a2
                widen_up_a = (a1 + ulp1_a) + (a2 + ulp2_a)
                widen_dn_a = (a1 - ulp1_a) + (a2 - ulp2_a)
            elif op == "-":
                target_fr = fr1 - fr2
                target_a = a1 - a2
                widen_up_a = (a1 + ulp1_a) - (a2 - ulp2_a)
                widen_dn_a = (a1 - ulp1_a) - (a2 + ulp2_a)
            else:
                raise ValueError(f"Unsupported op {op!r}")

            diff_a = alit - target_a
            diff_fr = fr_lit - target_fr

            lit_matches_decl = (fr_decl == fr_lit) if fr_decl is not None else False
            dir_matches = (tag_dir == exp_dir)
            if exp_dir == "up":
                arb_exact_ok = float(diff_a.lower()) > 0.0
                fr_exact_ok = diff_fr > 0
                widen_diff_a = alit - widen_up_a
                arb_1ulp_ok = float(widen_diff_a.lower()) > 0.0
            elif exp_dir == "down":
                arb_exact_ok = float(diff_a.upper()) < 0.0
                fr_exact_ok = diff_fr < 0
                widen_diff_a = alit - widen_dn_a
                arb_1ulp_ok = float(widen_diff_a.upper()) < 0.0
            else:
                raise ValueError(f"Unsupported exp_dir {exp_dir!r}")

            ok = lit_matches_decl and dir_matches and arb_exact_ok and fr_exact_ok
            if ok:
                passed += 1
            else:
                failed += 1

            rows.append({
                "field": field,
                "line": tag_info["line"],
                "desc": desc,
                "dir": tag_dir,
                "expected_dir": exp_dir,
                "op1": {"file": f1, "key": k1, "val": txt1},
                "op": op,
                "op2": {"file": f2, "key": k2, "val": txt2},
                "lit": tag_lit,
                "decl_lit": decl_lit,
                "lit_matches_decl": lit_matches_decl,
                "target_arb_str": target_a.str(22),
                "lit_arb_str": alit.str(22),
                "slack_arb_str": diff_a.str(12),
                "arb_exact_ok": arb_exact_ok,
                "fr_exact_ok": fr_exact_ok,
                "arb_1ulp_widened_ok": arb_1ulp_ok,
                "widen_slack_arb_str": widen_diff_a.str(12),
                "status": "PASS" if ok else "FAIL",
            })

        return {
            "prec_bits": prec,
            "total": len(spec),
            "passed": passed,
            "failed": failed,
            "rows": rows,
        }
    finally:
        ctx.prec = old_prec


# ---------------------------------------------------------------------------
# 2. Negated-Match (`-re:`) & `-c2[0]` Negative-Literal Rows Auditor
# ---------------------------------------------------------------------------

DOCUMENTED_NEG_ROWS = {
    ("lean/CWFlow/Hairclip/C1/Gamma0Data.lean", 23),
    ("lean/CWFlow/Hairclip/C1/Gamma0Data.lean", 27),
    ("lean/CWFlow/Hairclip/Cells/Table.lean", 32),
    ("lean/CWFlow/Hairclip/Cells/Table.lean", 320),
    ("lean/CWFlow/Hairclip/Cells/Table.lean", 560),
}


def audit_negated_c2_rows(prec: int = 256) -> dict[str, Any]:
    """
    Explicitly verify in 256-bit `arb` and exact `Fraction`:
      (a) All 5 documented `-c2[0]` / negative-literal rows (`C1/Gamma0Data.lean:23,27`,
          `Cells/Table.lean:32,320,560`), verifying sign preservation (`lit < 0`, `raw < 0`),
          source text match, and exact directional enclosure;
      (b) All `-re:` negated regex certificate matches (`M1Tip.lean:31`, `Numerics.lean:55`),
          verifying file raw `< 0` negated to positive target and checked against `lit`.
    """
    old_prec = ctx.prec
    ctx.prec = prec
    try:
        nt_rows = NT.run(all_hairclip_lean_files(), lean_dir=str(LEAN_DIR))
        neg_rows: list[dict[str, Any]] = []
        passed = 0
        failed = 0

        for r in nt_rows:
            rel_file = f"lean/{r['lean']}"
            key_s = r.get("key") or ""
            is_neg_regex = key_s.startswith("-")
            is_doc_neg = (rel_file, r["line"]) in DOCUMENTED_NEG_ROWS
            if not (is_neg_regex or is_doc_neg):
                continue

            lits = r.get("lit") or []
            raws = r.get("raw") or []
            if not lits or not raws:
                failed += 1
                neg_rows.append({"file": rel_file, "line": r["line"], "key": key_s, "status": "FAIL", "error": "missing lit/raw"})
                continue

            fr_lit = Fraction(lits[0])
            if is_neg_regex:
                pos_key = key_s[1:]
                pos_raws = NT.read_raw(r["path"], pos_key)
                if len(pos_raws) != 1:
                    failed += 1
                    neg_rows.append({"file": rel_file, "line": r["line"], "key": key_s, "status": "FAIL", "error": f"expected 1 regex match, got {len(pos_raws)}"})
                    continue
                r_underlying = pos_raws[0]
                fr_underlying = NT.exact_value(r_underlying)
                if fr_underlying is None:
                    fr_underlying = Fraction(r_underlying)
                target_fr = -fr_underlying
                sign_ok = (fr_underlying < 0) and (fr_lit > 0)
                category = "neg_regex"
            else:
                r_raw = raws[0]
                fr_exact = NT.exact_value(r_raw)
                target_fr = fr_exact if fr_exact is not None else Fraction(r_raw)
                sign_ok = (target_fr < 0) and (fr_lit < 0)
                category = "neg_c2_literal"

            lit_in_source = (lits[0].text in r.get("decl", "")) or (f"-{lits[0].text.lstrip('-')}" in r.get("decl", ""))
            a_lit = frac_to_arb(fr_lit, prec)
            a_target = frac_to_arb(target_fr, prec)
            delta_a = a_lit - a_target
            delta_fr = fr_lit - target_fr

            d = r.get("dir", "")
            if d == "up":
                bound_ok = (delta_fr >= 0) and (
                    (float(delta_a.lower()) >= 0.0) or (delta_fr == 0 and delta_a.contains(0))
                )
            elif d == "down":
                bound_ok = (delta_fr <= 0) and (
                    (float(delta_a.upper()) <= 0.0) or (delta_fr == 0 and delta_a.contains(0))
                )
            elif d == "exact":
                bound_ok = (delta_fr == 0) and delta_a.contains(0)
            else:
                bound_ok = False

            ok = sign_ok and lit_in_source and bound_ok and (r["status"] == "OK")
            if ok:
                passed += 1
            else:
                failed += 1

            neg_rows.append({
                "category": category,
                "file": rel_file,
                "line": r["line"],
                "field": r["field"],
                "key": key_s,
                "cert_file": r["file"],
                "dir": d,
                "lit": lits[0].text,
                "target_arb": a_target.str(22),
                "lit_arb": a_lit.str(22),
                "delta_arb": delta_a.str(12),
                "sign_ok": sign_ok,
                "lit_in_source": lit_in_source,
                "bound_ok": bound_ok,
                "status": "PASS" if ok else "FAIL",
            })

        return {
            "prec_bits": prec,
            "total": len(neg_rows),
            "passed": passed,
            "failed": failed,
            "rows": neg_rows,
        }
    finally:
        ctx.prec = old_prec


# ---------------------------------------------------------------------------
# 3. Lean `@cert` Declaration Mapper (maps all 1,057 rows -> Lean decls)
# ---------------------------------------------------------------------------

DECL_START_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(structure|theorem|lemma|def|abbrev)\s+([A-Za-z0-9_'.]+)"
)
NS_START_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
NS_END_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_.]+)?")
PROP_FIELD_RE = re.compile(r"^\s*([A-Za-z0-9_']+)\s*:\s*")
ASSIGN_FIELD_RE = re.compile(r"^\s*([A-Za-z0-9_']+)\s*:=\s*")


def _build_decl_line_index(files: list[Path]) -> dict[tuple[str, int], dict[str, Any]]:
    index: dict[tuple[str, int], dict[str, Any]] = {}
    for fpath in files:
        lines = fpath.read_text(encoding="utf-8").splitlines()
        ns_stack: list[str] = []
        current_decl: dict[str, Any] | None = None
        in_comment = False

        for idx, line in enumerate(lines, start=1):
            stripped = line.strip()
            if in_comment:
                if "-/" in line:
                    in_comment = False
                continue
            if line.lstrip().startswith("/-"):
                if "-/" not in line:
                    in_comment = True
                continue
            if stripped.startswith("--"):
                continue

            ns_m = NS_START_RE.match(line)
            if ns_m:
                ns_stack = ns_m.group(1).split(".")
                current_decl = None
                continue
            end_m = NS_END_RE.match(line)
            if end_m:
                if end_m.group(1):
                    parts = end_m.group(1).split(".")
                    if len(ns_stack) >= len(parts) and ns_stack[-len(parts):] == parts:
                        ns_stack = ns_stack[:-len(parts)]
                else:
                    ns_stack = []
                current_decl = None
                continue

            dm = DECL_START_RE.match(line)
            if dm and not line.startswith("  "):
                kind_kw, decl_name = dm.group(1), dm.group(2)
                fq = ".".join(ns_stack + [decl_name]) if ns_stack else decl_name
                is_prop_struct = False
                if kind_kw == "structure":
                    # Join multi-line signature up to `where` to detect `: Prop`
                    sig = line
                    k = idx
                    while "where" not in sig and k < len(lines) and (k - idx) < 8:
                        sig += " " + lines[k]
                        k += 1
                    is_prop_struct = bool(re.search(r":\s*Prop\b", sig))
                current_decl = {
                    "kind_kw": kind_kw,
                    "short_name": decl_name,
                    "fq_name": fq,
                    "is_prop_struct": is_prop_struct,
                    "start_line": idx,
                    "header_line": line,
                }

            index[(str(fpath), idx)] = {
                "ns": ".".join(ns_stack),
                "decl": current_decl,
                "line_text": stripped,
            }
    return index


def map_cert_tags_to_lean_decls() -> list[dict[str, Any]]:
    """
    Use `numerics_table.run()` to obtain all 1,057 `@cert` rows across 18 files and map
    each row to its enclosing Lean declaration (`struct_prop_field`, `theorem`,
    `data_struct_field`, `data_def_field`, `scalar_or_vec_def`, `prop_def`).
    """
    lean_files = all_hairclip_lean_files()
    nt_rows = NT.run(lean_files, lean_dir=str(LEAN_DIR))
    file_paths = sorted({LEAN_DIR / r["lean"] for r in nt_rows})
    line_index = _build_decl_line_index(file_paths)
    lines_cache = {fp: fp.read_text(encoding="utf-8").splitlines() for fp in file_paths}

    mapped: list[dict[str, Any]] = []
    for r in nt_rows:
        fpath = LEAN_DIR / r["lean"]
        flines = lines_cache[fpath]
        tag_line = r["line"]

        # Locate the first declaration/field line at or after `@cert` comment end
        target_line = tag_line
        in_blk = True
        for scan in range(tag_line - 1, min(len(flines), tag_line + 25)):
            s = flines[scan].strip()
            if in_blk:
                if "-/" in s:
                    in_blk = False
                continue
            if not s or s.startswith("--") or s.startswith("/-"):
                continue
            target_line = scan + 1
            break

        meta = line_index.get((str(fpath), target_line), {})
        decl = meta.get("decl")
        ltext = meta.get("line_text", "")

        target_kind = "unknown"
        struct_field = None
        def_name = decl["fq_name"] if decl else None
        if decl:
            if decl["kind_kw"] in ("theorem", "lemma"):
                target_kind = "theorem"
            elif decl["is_prop_struct"]:
                target_kind = "struct_prop_field"
                fm = PROP_FIELD_RE.match(ltext)
                if fm:
                    struct_field = fm.group(1)
            elif decl["kind_kw"] == "structure":
                target_kind = "data_struct_field"
                fm = PROP_FIELD_RE.match(ltext)
                if fm:
                    struct_field = fm.group(1)
            elif decl["kind_kw"] in ("def", "abbrev"):
                if ": Prop" in decl["header_line"]:
                    target_kind = "prop_def"
                else:
                    am = ASSIGN_FIELD_RE.match(ltext)
                    if am and not ltext.startswith("def "):
                        target_kind = "data_def_field"
                        struct_field = am.group(1)
                    else:
                        target_kind = "scalar_or_vec_def"

        mapped.append({
            "rel_file": f"lean/{r['lean']}",
            "line": tag_line,
            "target_line": target_line,
            "clause": r["clause"],
            "nt_field": r["field"],
            "dir": r.get("dir", ""),
            "lits": r.get("lit") or [],
            "raws": r.get("raw") or [],
            "key": r.get("key", ""),
            "target_kind": target_kind,
            "decl_fq": def_name,
            "decl_short": decl["short_name"] if decl else None,
            "field": struct_field,
            "line_text": ltext,
        })

    return mapped


# ---------------------------------------------------------------------------
# 4. Lean AST Polarity Matcher & Role Classifier
# ---------------------------------------------------------------------------

HYPOTHESIS_PARAM_SUFFIXES = {
    "Numerics", "Endgame", "M1Tip", "Garding", "WeightSups", "T2IR", "LemmaD0",
    "CTables", "NumEIW", "NumEIT", "NumE0T", "NumE02T", "NumE0N", "NumSpectral",
    "NumGard", "NumMod", "NumModE0", "NumModFF", "NumNl0", "NumD1", "NumD1L2",
    "TipS", "SAHyp", "SAHypT", "DProfFacts", "DProfFactsC", "RampChart",
    "RampChartC", "CoreChart", "CoreChartC", "CellsCert", "GramMem", "MStripU",
    "MStripR", "MPieces", "NlPairV", "Coercivity", "Gamma0Hyp", "E02Hyp", "EIHyp",
    "ModHyp", "TipEncl", "MarchCellBound", "AnchorBound",
}


def short_name(fq: str) -> str:
    return fq.rsplit(".", 1)[-1] if fq else ""


def is_hyp_param_list(params: list[str]) -> bool:
    return any(short_name(p) in HYPOTHESIS_PARAM_SUFFIXES for p in params)


def _match_lit_in_list(fr_lit: Fraction, lits: list[dict[str, Any]]) -> list[int]:
    pols = []
    for lo in lits:
        try:
            r = Fraction(int(lo["num"]), int(lo["den"]))
        except Exception:
            continue
        if r == fr_lit:
            pols.append(int(lo["pol"]))
    return pols


def audit_with_lean_ast(ast_json: dict[str, Any]) -> dict[str, Any]:
    """
    Cross-check all `@cert` rows against elaborated `Lean.Expr` ASTs from `lean_ast_polarity.lean`.
    """
    props = ast_json.get("props", [])
    defs = ast_json.get("defs", [])

    defs_by_fq: dict[str, dict[str, Fraction]] = {}
    alias_parents: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for d in defs:
        mp: dict[str, Fraction] = {}
        for ent in d.get("entries", []):
            mp[ent["path"]] = Fraction(int(ent["num"]), int(ent["den"]))
        defs_by_fq[d["decl"]] = mp
        for al in d.get("aliases", []):
            tgt = al["target"]
            t_parts = tgt.split(".")
            t_qual = ".".join(t_parts[-2:]) if len(t_parts) >= 2 else short_name(tgt)
            alias_parents[tgt].append((d["decl"], al["path"]))
            alias_parents[t_qual].append((d["decl"], al["path"]))
            alias_parents[short_name(tgt)].append((d["decl"], al["path"]))

    props_by_decl: dict[str, dict[str, Any]] = {}
    proved_prop_defs: set[str] = set()
    for p in props:
        props_by_decl[p["decl"]] = p
        if p["kind"] == "theorem" and not is_hyp_param_list(p.get("params", [])):
            for occ in list(p.get("lits", [])) + list(p.get("refs", [])):
                for seg in occ.get("ctx", "").split("/"):
                    if seg.startswith("unfold:"):
                        proved_prop_defs.add(seg[len("unfold:"):])

    role_of_decl: dict[str, tuple[str, int]] = {}
    for p in props:
        decl = p["decl"]
        kind = p["kind"]
        params = p.get("params", [])
        if kind == "struct_prop_field":
            role_of_decl[decl] = ("assumed", +1)
        elif kind == "theorem":
            if is_hyp_param_list(params):
                role_of_decl[decl] = ("passthrough", 0)
            else:
                role_of_decl[decl] = ("proved", -1)
        elif kind == "prop_def":
            if decl in proved_prop_defs:
                role_of_decl[decl] = ("proved_def_covered", 0)
            elif not is_hyp_param_list(params) and params == []:
                role_of_decl[decl] = ("proved_def_standalone", -1)
            else:
                role_of_decl[decl] = ("passthrough", 0)

    field_obs: dict[tuple[str, str], list[tuple[str, str, int, str]]] = defaultdict(list)
    const_obs: dict[tuple[str, str | None], list[tuple[str, str, int, str]]] = defaultdict(list)

    for p in props:
        decl = p["decl"]
        role_name, role_sign = role_of_decl.get(decl, ("passthrough", 0))
        if role_sign == 0:
            continue
        for ref in p.get("refs", []):
            eff_pol = role_sign * int(ref["pol"])
            ctx_s = ref.get("ctx", "")
            if ref["kind"] == "struct_field":
                s_short = short_name(ref.get("struct", ""))
                f_name = ref.get("field", "")
                obj_s = ref.get("obj", "")
                field_obs[(s_short, f_name)].append((decl, role_name, eff_pol, ctx_s))
                if obj_s and not obj_s.startswith("fvar:"):
                    field_obs[(short_name(obj_s), f_name)].append((decl, role_name, eff_pol, ctx_s))
            elif ref["kind"] == "const_ref":
                c_short = short_name(ref.get("name", ""))
                parts = ref.get("name", "").split(".")
                c_qual = ".".join(parts[-2:]) if len(parts) >= 2 else c_short
                idx_s = ref.get("idx")
                const_obs[(c_short, idx_s)].append((decl, role_name, eff_pol, ctx_s))
                const_obs[(c_qual, idx_s)].append((decl, role_name, eff_pol, ctx_s))

    rows = map_cert_tags_to_lean_decls()
    results: list[dict[str, Any]] = []
    counts: dict[str, int] = defaultdict(int)

    for row in rows:
        exp_dir = row["dir"]
        lits = row["lits"]
        tkind = row["target_kind"]
        decl_fq = row["decl_fq"] or ""
        decl_sh = row["decl_short"] or ""
        field = row["field"] or row["nt_field"]

        observations: list[tuple[str, str, int, str]] = []
        ast_val_match: bool | None = None

        # Prefer Lean AST truth (`props_by_decl`) if this `(decl, field)` is a `struct_prop_field`
        prop_field_hit = None
        if decl_sh and field:
            cand_key = f"{decl_fq}.{field}"
            prop_field_hit = props_by_decl.get(cand_key)
            if prop_field_hit is None:
                suffix = f".{decl_sh}.{field}"
                prop_field_hit = next(
                    (x for k, x in props_by_decl.items() if k.endswith(suffix) and x["kind"] == "struct_prop_field"),
                    None,
                )

        if prop_field_hit is not None or (tkind == "struct_prop_field" and decl_sh and field):
            p = prop_field_hit
            if p is not None and lits:
                _, rsign = role_of_decl.get(p["decl"], ("assumed", +1))
                for L in lits:
                    for ap in _match_lit_in_list(Fraction(L), p.get("lits", [])):
                        observations.append((p["decl"], "assumed", rsign * ap, "direct_field"))

        elif tkind == "theorem" and decl_sh:
            p = props_by_decl.get(decl_fq)
            if p is None:
                suffix = f".{decl_sh}"
                p = next((x for k, x in props_by_decl.items() if k.endswith(suffix) and x["kind"] == "theorem"), None)
            if p is not None and lits:
                rname, rsign = role_of_decl.get(p["decl"], ("proved", -1))
                if rsign != 0:
                    for L in lits:
                        for ap in _match_lit_in_list(Fraction(L), p.get("lits", [])):
                            observations.append((p["decl"], rname, rsign * ap, "direct_thm"))

        elif tkind == "data_struct_field" and decl_sh and field:
            observations.extend(field_obs.get((decl_sh, field), []))
            if lits:
                for _dfq, dmap in defs_by_fq.items():
                    for pth, rval in dmap.items():
                        if pth == field or pth.endswith(f".{field}"):
                            ast_val_match = (rval == Fraction(lits[0]))

        elif tkind == "data_def_field" and decl_sh and field:
            observations.extend(field_obs.get((decl_sh, field), []))
            observations.extend(field_obs.get(("Cell" if decl_sh.startswith("cell") else decl_sh, field), []))
            observations.extend(field_obs.get(("Tail" if decl_sh == "tail" else decl_sh, field), []))
            observations.extend(field_obs.get(("SAConsts" if decl_sh == "SAlit" else decl_sh, field), []))
            dmap = defs_by_fq.get(decl_fq)
            if dmap is not None and lits:
                if len(lits) == 1 and field in dmap:
                    ast_val_match = (dmap[field] == Fraction(lits[0]))
                elif len(lits) > 1:
                    ast_val_match = all(
                        dmap.get(f"{field}[{i}]") == Fraction(L)
                        for i, L in enumerate(lits)
                        if f"{field}[{i}]" in dmap
                    ) or None

        elif tkind == "scalar_or_vec_def" and decl_sh:
            parts = decl_fq.split(".")
            qual = ".".join(parts[-2:]) if len(parts) >= 2 else decl_sh
            if len(lits) <= 1:
                observations.extend(const_obs.get((qual, None), []))
                observations.extend(const_obs.get((qual, "*"), []))
                if not observations:
                    observations.extend(const_obs.get((decl_sh, None), []))
                    observations.extend(const_obs.get((decl_sh, "*"), []))
            else:
                for vi in range(len(lits)):
                    observations.extend(const_obs.get((qual, str(vi)), []))
                observations.extend(const_obs.get((qual, "*"), []))
                if not observations:
                    for vi in range(len(lits)):
                        observations.extend(const_obs.get((decl_sh, str(vi)), []))
                    observations.extend(const_obs.get((decl_sh, "*"), []))

            # Also propagate through container `def` alias edges (e.g. `dR0 -> dRamp[0]`, `A15.c0_aup -> A15.cell0.aup`)
            if not observations:
                seen_aliases: set[tuple[str, str]] = set()
                queue: list[tuple[str, str]] = []
                for k_alias in (decl_fq, qual, decl_sh):
                    for pair in alias_parents.get(k_alias, []):
                        if pair not in seen_aliases:
                            seen_aliases.add(pair)
                            queue.append(pair)
                while queue:
                    p_fq, p_path = queue.pop(0)
                    p_sh = short_name(p_fq)
                    # Check vector/scalar parent usage (`dRamp[0]`)
                    m_idx = re.fullmatch(r"\[(\d+)\]", p_path)
                    if m_idx:
                        idx_str = m_idx.group(1)
                        observations.extend(const_obs.get((p_sh, idx_str), []))
                        observations.extend(const_obs.get((p_sh, "*"), []))
                    elif p_path:
                        # Struct field inside container def (`A15.cell0.aup` or `SAlit.gp[0]`)
                        f_leaf = p_path.split(".")[-1].split("[")[0]
                        observations.extend(field_obs.get((p_sh, f_leaf), []))
                        if p_sh.startswith("cell"):
                            observations.extend(field_obs.get(("Cell", f_leaf), []))
                        elif p_sh == "tail":
                            observations.extend(field_obs.get(("Tail", f_leaf), []))
                        elif p_sh == "SAlit":
                            observations.extend(field_obs.get(("SAConsts", f_leaf), []))
                    # Walk up one more level if parent is embedded in a `.table` / higher struct
                    p_parts = p_fq.split(".")
                    p_qual = ".".join(p_parts[-2:]) if len(p_parts) >= 2 else p_sh
                    for k_up in (p_fq, p_qual, p_sh):
                        for nxt in alias_parents.get(k_up, []):
                            if nxt not in seen_aliases and len(seen_aliases) < 32:
                                seen_aliases.add(nxt)
                                queue.append((nxt[0], p_path or nxt[1]))

            dmap = defs_by_fq.get(decl_fq)
            if dmap is None:
                dmap = next(
                    (mp for k, mp in defs_by_fq.items() if k.endswith(f".{qual}") or k.endswith(f".{decl_sh}")),
                    None,
                )
            if dmap is not None and lits:
                if "" in dmap and len(lits) == 1:
                    ast_val_match = (dmap[""] == Fraction(lits[0]))
                elif len(lits) > 1 and all(f"[{i}]" in dmap for i in range(len(lits))):
                    ast_val_match = all(dmap[f"[{i}]"] == Fraction(L) for i, L in enumerate(lits))

        pol_set = {o[2] for o in observations}
        if ast_val_match is False:
            status = "LIT_VALUE_MISMATCH"
        elif not observations:
            status = "UNCONSTRAINED"
        elif exp_dir == "up":
            if -1 in pol_set:
                status = "POLARITY_MISMATCH"
            elif +1 in pol_set:
                status = "PASS" if 0 not in pol_set else "PASS_WITH_EXACT_REF"
            else:
                status = "AMBIGUOUS_EXACT_ONLY"
        elif exp_dir == "down":
            if +1 in pol_set:
                status = "POLARITY_MISMATCH"
            elif -1 in pol_set:
                status = "PASS" if 0 not in pol_set else "PASS_WITH_EXACT_REF"
            else:
                status = "AMBIGUOUS_EXACT_ONLY"
        elif exp_dir == "exact":
            if 0 in pol_set:
                status = "PASS"
            else:
                status = "PASS_EXACT_IN_INEQ"
        else:
            status = "UNKNOWN_DIR"

        counts[status] += 1
        results.append({
            "file": row["rel_file"],
            "line": row["line"],
            "decl": decl_fq,
            "field": field,
            "dir": exp_dir,
            "lits": [L.text for L in lits],
            "ast_val_match": ast_val_match,
            "obs_count": len(observations),
            "pols": sorted(pol_set),
            "sample_obs": [
                {"decl": d, "role": r, "eff_pol": ep, "ctx": c}
                for (d, r, ep, c) in observations[:5]
            ],
            "status": status,
        })

    return {
        "total_rows": len(results),
        "counts": dict(counts),
        "mismatches": [r for r in results if r["status"] in ("POLARITY_MISMATCH", "LIT_VALUE_MISMATCH")],
        "unconstrained": [r for r in results if r["status"] == "UNCONSTRAINED"],
        "ambiguous_exact": [r for r in results if r["status"] == "AMBIGUOUS_EXACT_ONLY"],
        "rows": results,
    }


# ---------------------------------------------------------------------------
# 5. Safe `lake env lean` runner (used in M4b when build lock is free)
# ---------------------------------------------------------------------------

def _assert_no_lean_running() -> None:
    if os.name == "nt":
        out = subprocess.check_output(
            ["tasklist", "/NH"], text=True, stderr=subprocess.DEVNULL
        )
        for line in out.splitlines():
            low = line.lower()
            if low.startswith("lake.exe") or low.startswith("lean.exe"):
                raise RuntimeError(
                    f"Refusing to launch `lake env lean`: active Lean/Lake process detected ({line.strip()})"
                )


def run_lean_ast_extractor(save_path: Path | None = None) -> dict[str, Any]:
    _assert_no_lean_running()
    tmp_dir = Path(tempfile.gettempdir())
    out_file = save_path if save_path is not None else (tmp_dir / f"cwflow_ast_{os.getpid()}.json")
    env = os.environ.copy()
    env["CWFLOW_AST_OUT"] = str(out_file)
    env["LEAN_NUM_THREADS"] = "1"
    cmd = ["lake", "env", "lean", str(LEAN_AST_SCRIPT)]
    proc = subprocess.run(cmd, cwd=str(LEAN_DIR), env=env, text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"`lake env lean` failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    data = json.loads(out_file.read_text(encoding="utf-8"))
    if save_path is None and out_file.exists():
        out_file.unlink()
    return data


# ---------------------------------------------------------------------------
# 6. Self-test suite (`--selftest`) — zero `lake`/`lean` needed
# ---------------------------------------------------------------------------

def run_selftest() -> dict[str, Any]:
    """Genuine unit tests covering 256-bit arb composites, -c2[0], tag mapping, and AST polarity algebra."""
    checks: list[tuple[str, bool, str]] = []

    # 1. Real 8 ModM composites must pass 256-bit arb check
    comp_res = audit_modm_composites()
    checks.append((
        "modm_composites_all_8_pass",
        comp_res["total"] == 8 and comp_res["passed"] == 8 and comp_res["failed"] == 0,
        f"{comp_res['passed']}/{comp_res['total']} passed",
    ))

    # 2. Tamper check: inverting `g13` expected_dir from `up` to `down` MUST fail 256-bit arb check
    tampered = list(MODM_COMPOSITES)
    g13 = tampered[0]
    tampered[0] = (g13[0], g13[1], g13[2], g13[3], g13[4], g13[5], "down", g13[7])
    tamper_res = audit_modm_composites(tampered)
    checks.append((
        "modm_composites_tamper_dir_detected",
        tamper_res["failed"] == 1 and tamper_res["rows"][0]["status"] == "FAIL",
        f"tampered failed={tamper_res['failed']}",
    ))

    # 3. Negated `-c2[0]` (5 rows) + `-re:` negated matches (2 rows) must all pass
    neg_res = audit_negated_c2_rows()
    neg_files = {(r["file"], r["line"]) for r in neg_res["rows"]}
    expected_5 = DOCUMENTED_NEG_ROWS
    checks.append((
        "negated_c2_and_regex_all_pass",
        expected_5.issubset(neg_files) and neg_res["total"] >= 5 and neg_res["failed"] == 0,
        f"{neg_res['passed']}/{neg_res['total']} passed (5 documented -c2[0]/neg rows present={expected_5.issubset(neg_files)})",
    ))

    # 4. Tag-to-decl mapper covers all >= 1,546 rows across >= 39 files cleanly
    mapped = map_cert_tags_to_lean_decls()
    distinct_files = {m["rel_file"] for m in mapped}
    unknown_kinds = [m for m in mapped if m["target_kind"] == "unknown"]
    checks.append((
        "tag_mapper_covers_all_rows",
        len(mapped) >= 1546 and len(distinct_files) >= 39 and len(unknown_kinds) == 0,
        f"rows={len(mapped)}, files={len(distinct_files)}, unknown={len(unknown_kinds)}",
    ))

    # 5. Synthetic Lean AST JSON end-to-end check on proved theorem, assumed struct field, alias def, and mismatch detection
    synth_ast = {
        "lean_version": "4.33.1",
        "props": [
            {
                "kind": "theorem",
                "decl": "CWFlow.Hairclip.H1_alpha_margin",
                "params": [],
                "lits": [
                    {"num": "127", "den": "100", "pol": -1, "ctx": "leL/mulL"},
                    {"num": "11739", "den": "100000000", "pol": -1, "ctx": "leL/mulR"},
                ],
                "refs": [],
            },
            {
                "kind": "struct_prop_field",
                "decl": "CWFlow.Hairclip.Endgame.NAbarUpper",
                "struct": "CWFlow.Hairclip.Endgame",
                "field": "NAbarUpper",
                "params": [],
                "lits": [{"num": "1", "den": "1000000", "pol": 1, "ctx": "leR"}],
                "refs": [],
            },
            {
                "kind": "struct_prop_field",
                "decl": "CWFlow.Hairclip.ModM.NumMod.g13",
                "struct": "CWFlow.Hairclip.ModM.NumMod",
                "field": "g13",
                "params": [],
                "lits": [],
                "refs": [{
                    "kind": "struct_field",
                    "name": "CWFlow.Hairclip.ModM.ModC0.g13",
                    "struct": "CWFlow.Hairclip.ModM.ModC0",
                    "field": "g13",
                    "obj": "fvar:C",
                    "idx": None,
                    "pol": 1,
                    "ctx": "leR",
                }],
            },
            {
                "kind": "struct_prop_field",
                "decl": "CWFlow.Hairclip.Step3.SA.DProfFacts.ramp",
                "struct": "CWFlow.Hairclip.Step3.SA.DProfFacts",
                "field": "ramp",
                "params": [],
                "lits": [],
                "refs": [{
                    "kind": "const_ref",
                    "name": "CWFlow.Hairclip.Step3.SA.dRamp",
                    "struct": "",
                    "field": "",
                    "obj": "",
                    "idx": "0",
                    "pol": 1,
                    "ctx": "leR",
                }],
            },
        ],
        "defs": [
            {
                "decl": "CWFlow.Hairclip.Step3.SA.dRamp",
                "entries": [{"path": "[0]", "num": "9071541685952167", "den": "1000000000000000000000"}],
                "aliases": [{"path": "[0]", "target": "CWFlow.Hairclip.Step3.SA.dR0"}],
            }
        ],
    }
    synth_res = audit_with_lean_ast(synth_ast)
    h1_row = next(r for r in synth_res["rows"] if r["decl"] and r["decl"].endswith("H1_alpha_margin"))
    na_row = next(r for r in synth_res["rows"] if r["field"] == "NAbarUpper")
    g13_row = next(r for r in synth_res["rows"] if r["field"] == "g13")
    dr0_row = next(r for r in synth_res["rows"] if r["decl"] and r["decl"].endswith("dR0"))
    h1_ok = h1_row["status"] == "PASS"
    na_ok = na_row["status"] == "PASS"
    g13_ok = g13_row["status"] == "PASS"
    dr0_ok = dr0_row["status"] == "PASS"
    checks.append((
        "synthetic_ast_polarity_pass",
        h1_ok and na_ok and g13_ok and dr0_ok,
        f"H1_alpha={h1_ok}, NAbarUpper={na_ok}, ModC.g13={g13_ok}, dR0_via_alias={dr0_ok}",
    ))

    # Flip polarity in synthetic AST (`pol: 1` on `11739/100000000` in proved H1_alpha_margin) -> MUST produce POLARITY_MISMATCH
    synth_ast["props"][0]["lits"][1]["pol"] = 1
    synth_bad = audit_with_lean_ast(synth_ast)
    h1_bad = next(r for r in synth_bad["rows"] if r["decl"] and r["decl"].endswith("H1_alpha_margin"))
    checks.append((
        "synthetic_ast_polarity_mismatch_detected",
        h1_bad["status"] == "POLARITY_MISMATCH",
        f"status={h1_bad['status']}",
    ))

    all_ok = all(c[1] for c in checks)
    return {
        "all_ok": all_ok,
        "checks": [{"name": n, "ok": ok, "detail": d} for (n, ok, d) in checks],
    }


# ---------------------------------------------------------------------------
# 7. CLI Entry Point
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description="CWFlow.Hairclip Lean AST polarity & composite certificate auditor")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--composite-only", action="store_true", help="Run 256-bit arb composite & -c2[0] & tag-inventory checks (no lake/lean)")
    mode.add_argument("--lean-json", type=Path, help="Run full AST polarity check from pre-generated lean_ast_polarity.lean JSON")
    mode.add_argument("--run-lean", action="store_true", help="Invoke `lake env lean` to elaborate ASTs and run full audit")
    mode.add_argument("--selftest", action="store_true", help="Run internal unit tests (no lake/lean)")
    ap.add_argument("--save-lean-json", type=Path, help="Optional path to persist raw Lean AST JSON when using --run-lean")
    ap.add_argument("--json-out", type=Path, help="Optional path to write full audit JSON report")
    args = ap.parse_args()

    if args.selftest:
        st = run_selftest()
        print("=== AST Polarity Auditor Selftest ===")
        for c in st["checks"]:
            mark = "PASS" if c["ok"] else "FAIL"
            print(f"  [{mark}] {c['name']}: {c['detail']}")
        if args.json_out:
            args.json_out.write_text(json.dumps(st, indent=2), encoding="utf-8")
        return 0 if st["all_ok"] else 1

    # Always run 256-bit arb ModM composites + -c2[0] audit
    comp_res = audit_modm_composites()
    neg_res = audit_negated_c2_rows()
    mapped = map_cert_tags_to_lean_decls()

    print(f"=== ModM/Const.lean 8 Composite Literals (256-bit arb, ctx.prec={comp_res['prec_bits']}) ===")
    for r in comp_res["rows"]:
        print(
            f"  [{r['status']}] {r['field']:7s} (L{r['line']:2d}) dir={r['dir']:4s} "
            f"lit={r['lit']}  target={r['target_arb_str']}  slack={r['slack_arb_str']}  "
            f"1ulp_safe={r['arb_1ulp_widened_ok']}"
        )
    print(f"Composites summary: {comp_res['passed']}/{comp_res['total']} PASS, {comp_res['failed']} FAIL\n")

    print(f"=== Negated -c2[0] Certificate Rows (256-bit arb, ctx.prec={neg_res['prec_bits']}) ===")
    for r in neg_res["rows"]:
        print(
            f"  [{r['status']}] {r['file']}:{r['line']} key={r['key']} dir={r['dir']} "
            f"lit={r['lit']} delta={r['delta_arb']} src_ok={r['lit_in_source']}"
        )
    print(f"Negated -c2[0] summary: {neg_res['passed']}/{neg_res['total']} PASS, {neg_res['failed']} FAIL\n")

    print(f"=== @cert Declaration Inventory ===")
    by_kind: dict[str, int] = defaultdict(int)
    for m in mapped:
        by_kind[m["target_kind"]] += 1
    print(f"  Expanded rows: {len(mapped)} across {len({m['rel_file'] for m in mapped})} files")
    for k, v in sorted(by_kind.items()):
        print(f"    {k}: {v}")

    report: dict[str, Any] = {
        "composites": comp_res,
        "negated_c2": neg_res,
        "inventory": {"total_rows": len(mapped), "by_kind": dict(by_kind)},
    }

    if args.composite_only:
        ok = comp_res["failed"] == 0 and neg_res["failed"] == 0
        if args.json_out:
            args.json_out.write_text(json.dumps(report, indent=2), encoding="utf-8")
        return 0 if ok else 1

    # Full AST check (either from --lean-json or --run-lean / default)
    if args.lean_json:
        ast_json = json.loads(args.lean_json.read_text(encoding="utf-8"))
    else:
        ast_json = run_lean_ast_extractor(save_path=args.save_lean_json)

    ast_res = audit_with_lean_ast(ast_json)
    report["lean_ast"] = {k: v for k, v in ast_res.items() if k != "rows"}
    print("\n=== Lean AST Polarity Verification ===")
    print(f"  Lean version: {ast_json.get('lean_version')}  props={ast_json.get('props_count')}  defs={ast_json.get('defs_count')}")
    for k, v in sorted(ast_res["counts"].items()):
        print(f"    {k}: {v}")
    if ast_res["mismatches"]:
        print("  MISMATCHES:")
        for m in ast_res["mismatches"][:30]:
            print(f"    [{m['status']}] {m['file']}:{m['line']} {m['decl']}.{m['field']} dir={m['dir']} pols={m['pols']}")

    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2), encoding="utf-8")

    ok = (
        comp_res["failed"] == 0
        and neg_res["failed"] == 0
        and len(ast_res["mismatches"]) == 0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
