#!/usr/bin/env python3
"""L-4 lint (WP23a_L L-4): in Lean 4 / Mathlib the body of `∫ x in a..b, BODY` (and `∫ x, BODY`) is parsed at
precedence 60, so it swallows a following `+ Y` / `- Y`:  `X * ∫ s in a..b, f s + Y`  means  `X * ∫ (f s + Y)`.

Flags every `∫` that is preceded (ignoring whitespace) by a binary operator `* + - / •` (i.e. not at the start of a
parenthesised group or of a statement side) and whose body contains a binary `+` or `-` at bracket depth 0 before the
body ends (at `=`, `≤`, `<`, `≥`, `>`, `≠`, `→`, `↔`, `∧`, `∨`, `:=`, `,`, `|`, a closing bracket, or `by`).
Comments (`--`, `/- -/`, docstrings) are skipped. Exit 1 if any hit.
Usage: python3 -B int_plus_lint.py FILE_OR_DIR ...
"""
import sys, os, re

STOP = ['=', '≤', '<', '≥', '>', '≠', '→', '↔', '∧', '∨', ':=', ',', '|', ' by ', '⟩']

def strip_comments(t):
    out = []; i = 0; n = len(t); depth = 0
    while i < n:
        if t.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and t.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if t[i] == '\n' else ' '); i += 1; continue
        if t.startswith('--', i):
            j = t.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        out.append(t[i]); i += 1
    return ''.join(out)

def body_has_toplevel_sum(t, k):
    """t[k] is just after the comma ending the binder. Scan the body."""
    d = 0; i = k; n = len(t); prev = ''
    while i < n:
        c = t[i]
        if c in '([{⟨': d += 1
        elif c in ')]}⟩':
            if d == 0: return False, i
            d -= 1
        elif d == 0:
            for s in STOP:
                if t.startswith(s, i):
                    # '-' inside '->' etc. handled by STOP order; ':=' before '='
                    return False, i
            if c in '+-' and prev.strip() and prev.strip()[-1] not in '([{⟨,*+-/^•':
                # binary + / - (not unary, not part of '-/')
                if not t.startswith('-/', i):
                    return True, i
        if not c.isspace(): prev = c
        i += 1
    return False, i

def lint_file(p):
    raw = open(p, encoding='utf-8').read()
    t = strip_comments(raw)
    hits = []
    for m in re.finditer('∫', t):
        i = m.start()
        j = i - 1
        while j >= 0 and t[j] in ' \t\n': j -= 1
        pre = t[j] if j >= 0 else ''
        if pre not in '*+-/•': continue
        # find the comma ending the binder: first ',' at depth 0 after ∫
        d = 0; k = i + 1
        while k < len(t):
            c = t[k]
            if c in '([{': d += 1
            elif c in ')]}': d -= 1
            elif c == ',' and d == 0: break
            k += 1
        has, at = body_has_toplevel_sum(t, k + 1)
        if has:
            line = t.count('\n', 0, i) + 1
            hits.append((line, raw.split('\n')[line - 1].strip()[:140]))
    return hits

def main(args):
    files = []
    for a in args:
        if os.path.isdir(a):
            for r, _, fs in os.walk(a):
                files += [os.path.join(r, f) for f in sorted(fs) if f.endswith('.lean')]
        else:
            files.append(a)
    total = 0
    for f in sorted(files):
        for line, txt in lint_file(f):
            print(f'{f}:{line}: ∫-body swallows a binary +/- after an operator: {txt}')
            total += 1
    print(f'int_plus_lint: {total} hit(s) in {len(files)} file(s)')
    return 1 if total else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
