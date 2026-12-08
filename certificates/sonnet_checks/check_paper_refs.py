#!/usr/bin/env python3
"""Read-only checker for paper/hairclip.tex (never modifies the paper).

Checks: brace balance, \\begin/\\end balance, \\label vs \\ref/\\eqref/\\cref,
cited CWFlow/... and certificates/... paths, and Step-2 (Evans) dependency wording.
Writes certificates/sonnet_checks/paper_audit_report.json.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TEX = ROOT / "paper" / "hairclip.tex"
REPORT = Path(__file__).resolve().parent / "paper_audit_report.json"


def strip_comments(text):
    out = []
    for line in text.splitlines():
        m = re.search(r"(?<!\\)%", line)
        out.append(line[: m.start()] if m else line)
    return "\n".join(out)


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def main():
    raw = TEX.read_text(encoding="utf-8")
    text = strip_comments(raw)
    report = {"file": str(TEX.relative_to(ROOT)).replace("\\", "/")}

    # braces (ignore escaped \{ \})
    cleaned = re.sub(r"\\[{}]", "", text)
    depth, minimum = 0, 0
    for ch in cleaned:
        depth += (ch == "{") - (ch == "}")
        minimum = min(minimum, depth)
    report["braces"] = {"final_depth": depth, "min_depth": minimum,
                        "balanced": depth == 0 and minimum == 0}

    # environments
    stack, env_errors = [], []
    for m in re.finditer(r"\\(begin|end)\{([^}]*)\}", text):
        kind, name = m.group(1), m.group(2)
        ln = line_of(text, m.start())
        if kind == "begin":
            stack.append((name, ln))
        elif not stack:
            env_errors.append(f"line {ln}: \\end{{{name}}} with no \\begin")
        else:
            top, tln = stack.pop()
            if top != name:
                env_errors.append(
                    f"line {ln}: \\end{{{name}}} closes \\begin{{{top}}} from line {tln}")
    for name, ln in stack:
        env_errors.append(f"line {ln}: \\begin{{{name}}} never closed")
    report["environments"] = {"errors": env_errors, "balanced": not env_errors}

    # labels / refs
    labels = re.findall(r"\\label\{([^}]*)\}", text)
    dup = sorted({l for l in labels if labels.count(l) > 1})
    refs = set()
    for m in re.finditer(r"\\(?:ref|eqref|cref|Cref|autoref|pageref)\{([^}]*)\}", text):
        for r in m.group(1).split(","):
            refs.add(r.strip())
    label_set = set(labels)
    report["labels"] = {
        "count": len(label_set),
        "duplicates": dup,
        "refs_without_label": sorted(refs - label_set),
        "labels_never_referenced": sorted(label_set - refs),
    }

    # cited paths
    cited = set()
    for m in re.finditer(r"((?:CWFlow|certificates|s1spec|s1_cap|s1_tight|lean)/[A-Za-z0-9_./\\*\-]+)", text):
        p = m.group(1).replace("\\_", "_").rstrip(".,;:)")
        cited.add(p)
    exists, missing, wild = [], [], []
    for p in sorted(cited):
        p = p.replace("\\_", "_")
        if "*" in p:
            wild.append(p)
            continue
        cands = [ROOT / p, ROOT / "lean" / p]
        if any(c.exists() for c in cands):
            exists.append(p)
            continue
        # allow module cited without extension
        if any(Path(str(c) + ".lean").exists() for c in cands):
            exists.append(p)
        else:
            missing.append(p)
    report["paths"] = {"cited": len(cited), "exist": exists,
                       "pending_or_missing": missing, "wildcards_skipped": wild}

    # Step 2 / Evans mentions: flag lines that look like required dependency
    evans = []
    for m in re.finditer(r"Evans|Step~?2", text):
        ln = line_of(text, m.start())
        line = text.splitlines()[ln - 1]
        omitted = re.search(r"omit|bypass|without|not (?:used|needed|required)|earlier|"
                            r"formerly|independent|dropped|completely", line, re.I)
        evans.append({"line": ln, "looks_like_omission_context": bool(omitted),
                      "text": line.strip()[:200]})
    report["step2_mentions"] = {
        "total": len(evans),
        "needs_manual_review": [e for e in evans if not e["looks_like_omission_context"]],
    }

    ok = (report["braces"]["balanced"] and report["environments"]["balanced"]
          and not report["labels"]["refs_without_label"] and not dup)
    report["overall_pass"] = ok
    try:
        REPORT.write_text(json.dumps(report, indent=2), encoding="utf-8")
    except PermissionError:
        print("# cannot write report here; emitting JSON on stdout", file=sys.stderr)
        if "--json" in sys.argv:
            print(json.dumps(report, indent=2))
            return 0 if ok else 1
    if "--json" not in sys.argv:
        print(json.dumps({k: (v if k in ("overall_pass",) else
                              {kk: (vv if not isinstance(vv, list) else len(vv))
                               for kk, vv in v.items()} if isinstance(v, dict) else v)
                          for k, v in report.items()}, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
