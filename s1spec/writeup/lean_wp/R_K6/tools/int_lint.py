#!/usr/bin/env python3
"""int_lint: flag every Lean integral whose body is followed, at the same bracket depth, by a binary + or -.

Mathlib's `∫ x in a..b, f` (and `∫ x, f`, `∑ x ∈ s, f`) parse the body at precedence 60 (some at 67), so in
`A * ∫ x in a..b, f x - ∫ x in a..b, g x` the first body may absorb `- ∫ ...`.  Rule enforced: an integral that is
followed by a top-level `+`/`-` must be wrapped as `(∫ ..., ...)`; a body that is itself a sum must be `∫ ..., (f + g)`.
Read-only, no Lean needed.  usage: int_lint.py FILE.lean [FILE.lean ...]   exit 1 if any hit."""
import sys, re
OPEN, CLOSE = "([{⟨", ")]}⟩"
BIG = ("∫", "∑", "∏")
STOP = re.compile(r"^(≤|≥|<|>|=|≠|∧|∨|↔|→|:=|\bby\b|\bfrom\b|\bat\b|\bwith\b|\|)")
def strip(src):
    out, i, d = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i): d += 1; i += 2; continue
        if d and src.startswith("-/", i): d -= 1; i += 2; continue
        if d: out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); j = len(src) if j < 0 else j; out.append(" " * (j - i)); i = j; continue
        out.append(src[i]); i += 1
    return "".join(out)
def lint(path):
    raw = open(path, encoding="utf-8").read().replace("\r\n", "\n"); s = strip(raw); hits = []
    for m in re.finditer("|".join(BIG), s):
        i = s.find(",", m.end())
        if i < 0: continue
        depth, j = 0, i + 1
        while j < len(s):
            ch = s[j]
            if ch in OPEN: depth += 1
            elif ch in CLOSE:
                if depth == 0: break
                depth -= 1
            elif depth == 0:
                if s.startswith("\n\n", j) or STOP.match(s[j:j + 5]): break
                if ch in "+-" and s[j - 1] in " \n" and s[j + 1:j + 2] in (" ", "\n", "∫", "("):
                    hits.append((raw.count("\n", 0, m.start()) + 1, raw.count("\n", 0, j) + 1)); break
            j += 1
    return hits
if __name__ == "__main__":
    bad = 0
    for p in sys.argv[1:]:
        for a, b in lint(p):
            bad += 1; print(f"{p}:{a}: integral body followed by top-level +/- at line {b}: parenthesise")
    print(f"int_lint: {bad} hit(s) in {len(sys.argv) - 1} file(s)"); sys.exit(1 if bad else 0)
