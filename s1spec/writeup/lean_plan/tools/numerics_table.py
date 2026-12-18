#!/usr/bin/env python3
"""numerics_table.py -- WP-13b: check every `@cert` tag of the Hairclip Lean sources against its certificate file.

New tag format (one `@cert` per docstring, no line break inside the tag; values with spaces in double quotes):

    @cert file=<path under /home/claude> key=<key path | re:<regex>> raw=<number | (n,n,..)> lit=<number | (n,n,..)> dir=<up|down> kind=<a|b|c|d>

  file  path under /home/claude (fallback: under /home/claude/s1spec).
  key   JSON files: key path; separators '.' or '/', list indices as .0 or [0] (greedy matching, so keys that
        contain '.' such as "1.5e-4" are fine).  '{a,b,c}' as last component = tuple of three keys.
        Other files: `re:<regex>` -- first match over the whole file (MULTILINE), group 1 is the number.
  raw   the certified value as printed by the certificate (checked against the file: must agree to 1e-12 rel.).
  lit   the literal that appears in the Lean declaration that follows the docstring (checked to occur there).
  dir   up   : the Lean statement uses lit as an UPPER bound  -> need lit >= raw
        down : lit is a LOWER bound                           -> need lit <= raw
  kind  a closed arithmetic, b cell inequality, c profile constant (arb), d trajectory fact (step 4).
  Extra clauses may follow after ';' (same fields, e.g. a verifier copy `constants_v4.json key=... dir=up`).

Legacy tags (older looser formats: file path first, `value=`, free-text keys, ...) are still parsed and checked as
well as possible (the literal is then inferred from the declaration); each is reported as NEEDS-MIGRATION with
the exact replacement text.

Comparisons are exact (Fraction).  Exit status: 1 on any FAIL or UNREADABLE row, else 0 (--strict: also on
legacy rows; --require-pin: also on certificate files whose sha256 is not pinned in FINAL_manifest_v40/v39/v38/v33/v32 or a
--manifest PATH given on the command line).
Modes: default table; --markdown OUT.md  (field <-> certificate table for the paper); --migrate OUT.txt
(list of replacements); --selftest.
"""
import argparse, glob, hashlib, json, os, re, sys
from fractions import Fraction

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..'))
LEAN_DIR = os.path.join(ROOT, 'lean', 'CWFlow', 'Hairclip')
MANIFESTS = [os.path.join(ROOT, 'certificates/MANIFEST_addendum.json'),
             's1spec/step4/p2/out_v40/FINAL_manifest_v40.json',
             's1spec/step4/p2/out_v39/FINAL_manifest_v39.json',
             's1spec/step4/p2/out_v38/FINAL_manifest_v38.json',
             's1spec/step4/p2/out_v33/FINAL_manifest_v33.json',
             's1spec/step4/p2/out/FINAL_manifest.json']
SEARCH_DIRS = ['s1spec/step3nl_v4c/v4cert/out', 's1spec/step3nl_v4/v4cert/out',
               's1spec/writeup/lemmaU/bulk/fix13_v37chain/t4_cert/out',
               's1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/out']
NAMES = ('file', 'key', 'raw', 'lit', 'dir', 'kind', 'value', 'status', 'def')
NUM = r'[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?'


class Fr(Fraction):
    """Fraction that remembers the text it was parsed from."""
    def __new__(cls, text):
        o = super().__new__(cls, text)
        o.text = text
        return o


class ExactFr(Fr):
    """A JSON number: the EXACT value of the binary double that the text denotes (RC1 S-2).  A certificate stores
    doubles; the certified statement is about that double, not about its shortest decimal text."""
    def __new__(cls, text):
        o = Fraction.__new__(cls, Fraction(float(text)))
        o.text = text
        return o


def exact_int(text):
    return Fr(text)


class Iv(Fr):
    """Interval from an arb string '[m +/- r]'; value = midpoint, .lo/.hi exact endpoints."""
    def __new__(cls, text):
        m = re.match(r'^\[\s*(%s)?\s*(?:\+/-\s*(%s))?\s*\]$' % (NUM, NUM), text.strip())
        if not m:
            raise ValueError('bad arb string')
        mid = Fraction(m.group(1)) if m.group(1) else Fraction(0)
        rad = Fraction(m.group(2)) if m.group(2) else Fraction(0)
        o = Fraction.__new__(cls, mid)
        o.text = m.group(1) or '0'
        o.lo, o.hi = mid - rad, mid + rad
        return o


def _mk(frac):
    o = Fraction.__new__(Fr, frac)
    o.text = '%.17g' % float(frac)
    return o


def _mk_iv(lo, hi):
    mid = (lo + hi) / 2
    o = Fraction.__new__(Iv, mid)
    o.text = '%.17g' % float(mid)
    o.lo, o.hi = lo, hi
    return o


def _exp_iv(q):
    """Rigorous exact-Fraction interval enclosure of exp(q)."""
    if q == 0:
        return _mk_iv(Fraction(1), Fraction(1))
    neg = q < 0
    p = -q if neg else q
    k = 0
    r = Fraction(p)
    while r > Fraction(1, 2):
        r /= 2
        k += 1
    term = Fraction(1)
    s = Fraction(1)
    for idx in range(1, 31):
        term = term * r / idx
        s += term
    rem = 2 * term * r / 31
    lo, hi = s, s + rem
    D = 10 ** 30
    for _ in range(k):
        lo = Fraction((lo.numerator * D) // lo.denominator, D)
        hi = Fraction((hi.numerator * D + hi.denominator - 1) // hi.denominator, D)
        lo, hi = lo * lo, hi * hi
    if neg:
        lo, hi = Fraction(1) / hi, Fraction(1) / lo
    return _mk_iv(lo, hi)


def hi_lo(x):
    return ends(x)


def ends(x):
    return (getattr(x, 'lo', x), getattr(x, 'hi', x))


def exact_value(R):
    """WP20P (R_WP20S2 F-3): the exact rational a dir=exact row must equal.  A JSON number (ExactFr) is already
    the exact double; a regex match inside a .json file (`dbl`) denotes the double of its text; any other value
    (a numeric string such as an env input, a match in a non-JSON text file) is the exact decimal of its text.
    Returns None for a non-point interval."""
    lo, hi = ends(R)
    if lo != hi:
        return None
    if isinstance(R, ExactFr) or not getattr(R, 'dbl', False):
        return Fraction(lo)
    return Fraction(float(R.text))


def load_json(path):
    with open(path, encoding='utf-8') as f:
        return json.load(f, parse_float=ExactFr, parse_int=exact_int)


# ----------------------------------------------------------------------------- key resolution
def resolve(obj, path):
    """Greedy key-path resolution; returns the value or raises KeyError."""
    if path == '':
        return obj
    if isinstance(obj, dict):
        # longest key first so that keys containing separators win
        for k in sorted(obj, key=len, reverse=True):
            if path == k:
                return obj[k]
            for sep in ('.', '/', '['):
                if path.startswith(k + sep):
                    rest = path[len(k) + (0 if sep == '[' else 1):]
                    try:
                        return resolve(obj[k], rest)
                    except KeyError:
                        pass
        # quoted key ["name"]
        m = re.match(r'^\["([^"]*)"\](.*)$', path)
        if m and m.group(1) in obj:
            return resolve(obj[m.group(1)], m.group(2).lstrip('./'))
        raise KeyError(path)
    if isinstance(obj, list):
        m = re.match(r'^\[?(\d+)\]?(?:[./]?(.*))$', path)
        if m and int(m.group(1)) < len(obj):
            return resolve(obj[int(m.group(1))], m.group(2) or '')
        if path.startswith('[*]'):
            return [resolve(x, path[3:].lstrip('./')) for x in obj]
        raise KeyError(path)
    raise KeyError(path)


def as_numbers(v):
    """Value -> list of Fr (scalar -> 1 element); raises ValueError if not numeric.
    Understands arb interval objects {'arb': '[m +/- r]', ...} and constants_v4 entries {'raw':..,'value':..,'dir':..}."""
    if isinstance(v, Fr):
        return [v]
    if isinstance(v, str):  # numeric string (e.g. an `args/env` entry): exact decimal
        try:
            return [Fr(v.strip())]
        except ValueError:
            raise ValueError('not numeric')
    if isinstance(v, dict):
        if isinstance(v.get('arb'), str):
            x = Iv(v['arb'])
            x.bound = v.get('bound')
            return [x]
        if isinstance(v.get('raw'), Fr):
            x = ExactFr(v['raw'].text)
            x.cdir = v.get('dir')
            return [x]
        # v40: literal-table entries {'certified_upper': <double>, 'literal': ..} (chart_addendum b_shell.literals) or
        # {'certified_lower': ..}: the certified one-sided bound; the tag's dir must agree (checked as for constants_v4 'dir').
        cu, cl = isinstance(v.get('certified_upper'), Fr), isinstance(v.get('certified_lower'), Fr)
        if cu != cl:
            x = ExactFr(v['certified_upper' if cu else 'certified_lower'].text)
            x.cdir = 'up' if cu else 'down'
            return [x]
        raise ValueError('not numeric')
    if isinstance(v, (list, tuple)) and len(v) == 1 and isinstance(v[0], list):
        return as_numbers(v[0])
    if isinstance(v, (list, tuple)) and v and all(isinstance(x, (Fr, dict)) for x in v):
        out = []
        for x in v:
            out += as_numbers(x)
        return out
    raise ValueError('not numeric')


def path_has(obj, key):
    try:
        resolve(obj, key)
        return True
    except KeyError:
        return False


def read_raw(path, key):
    """Return list of Fr read from the certificate (json key path or re:<regex>)."""
    if key.startswith('re:') or key.startswith('-re:'):
        neg = key.startswith('-')
        pat = key[4:] if neg else key[3:]
        with open(path, encoding='utf-8', errors='replace') as f:
            txt = f.read()
        m = re.search(pat, txt, re.M)
        if not m:
            raise KeyError('regex not found: ' + pat)
        v = Fr(m.group(1))
        out = Fr(('-' + v.text.lstrip('-')) if v >= 0 else v.text.lstrip('-')) if neg else v
        # WP20P (R_WP20S2 F-3): a number matched inside a JSON file is the text of a binary double; dir=exact rows
        # compare the literal with the EXACT value of that double (see exact_value), not with the decimal text.
        out.dbl = path.endswith('.json')
        return [out]
    if not path.endswith('.json'):
        raise KeyError('non-JSON file: use key=re:<regex> with one capture group')
    obj = load_json(path)
    key = re.sub(r'\s+\(.*\)\s*$', '', key.replace('%2D', '-')) if ' (' in key and not key.startswith('1/(') else key.replace('%2D', '-')
    m1 = re.match(r'^1/\(1 - (.+)\)$', key)
    if m1:  # derived: 1/(1 - x), exact in the double x
        x = read_raw(path, m1.group(1))
        if len(x) != 1 or hi_lo(x[0])[0] != hi_lo(x[0])[1]:
            raise KeyError('derived key needs a point value')
        return [_mk(Fraction(1) / (1 - x[0]))]
    m_exp = re.match(r'^exp\((.+)\)$', key)
    if m_exp:  # derived: exp(x), rigorous rational interval over the certified interval of x
        x = read_raw(path, m_exp.group(1))
        if len(x) != 1:
            raise KeyError('exp(key) needs a scalar value')
        xlo, xhi = hi_lo(x[0])
        elo, _ = hi_lo(_exp_iv(xlo))
        _, ehi = hi_lo(_exp_iv(xhi))
        return [_mk_iv(elo, ehi)]
    if '/*/' in key:  # aggregate over the children: max of |.| entries, min of a '-name' entry (= -max of values)
        pre, post = key.split('/*/', 1)
        base = resolve(obj, pre)
        vals = [as_numbers(resolve(ch, post))[0] for ch in base.values()]
        return [_mk(-max(vals)) if post.startswith('-') else _mk(max(vals))]
    if isinstance(obj, dict) and 'constants' in obj and not path_has(obj, re.sub(r'[./]?\{[^}]*\}$', '', key)):
        key = 'constants.' + key
    mr = re.match(r'^(.*?)[./]([A-Za-z_]\w*?)(\d+)\.\.\2(\d+)$', key)
    if mr and int(mr.group(3)) <= int(mr.group(4)):  # v40: range 'name0..name4' as last component = tuple {name0,...,name4}
        key = '%s.{%s}' % (mr.group(1), ','.join('%s%d' % (mr.group(2), i) for i in range(int(mr.group(3)), int(mr.group(4)) + 1)))
    m = re.match(r'^(.*?)[./]?\{([^}]*)\}$', key)
    if m:  # tuple of keys
        base = resolve(obj, m.group(1))
        return [as_numbers(resolve(base, k.strip()))[0] for k in m.group(2).split(',')]
    return as_numbers(resolve(obj, key))


def locate(fpath, hint_dir=None):
    norm = fpath.replace('\\', '/')
    if norm.startswith('/home/claude/'):
        norm = norm[len('/home/claude/'):]
    cands = [os.path.join(ROOT, norm), os.path.join(ROOT, 's1spec', norm)]
    for c in cands:
        if os.path.isfile(c):
            return c, (None if c == cands[0] else 'path should read s1spec/' + norm)
    if '/' not in norm:  # bare basename of a verifier copy
        dirs = ([hint_dir] if hint_dir else []) + [os.path.join(ROOT, d) for d in SEARCH_DIRS]
        for d in dirs:
            c = os.path.join(d, norm)
            if os.path.isfile(c):
                return c, 'bare file name; use ' + os.path.relpath(c, ROOT).replace('\\', '/')
    return None, None


_manifest_txt = None
def pinned(path):
    global _manifest_txt
    if _manifest_txt is None:
        _manifest_txt = ''
        for m in MANIFESTS + ['s1spec/step3nl_v4c/v4cert/out/constants_v4.json']:
            p = os.path.join(ROOT, m)
            if os.path.isfile(p):
                _manifest_txt += open(p, encoding='utf-8', errors='replace').read().lower()
    h = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    return h in _manifest_txt, h


# ----------------------------------------------------------------------------- tag parsing
def split_fields(s):
    """name=value pairs; values may be quoted, or (legacy) run to the next ' name=' token."""
    pos = [(m.start(1), m.end(0), m.group(1)) for m in re.finditer(r'(?:(?<=\s)|^)(%s)=' % '|'.join(NAMES), s)]
    out = {}
    for i, (st, en, nm) in enumerate(pos):
        end = pos[i + 1][0] if i + 1 < len(pos) else len(s)
        v = s[en:end].strip()
        if v.startswith('"') and v.count('"') >= 2:
            v = v[1:v.index('"', 1)]
        out[nm] = v
    return out, (s[:pos[0][0]].strip() if pos else s.strip())


def parse_numtuple(s):
    s = s.strip()
    m = re.match(r'^\(?\s*(%s(?:\s*,\s*%s)*)\s*\)?' % (NUM, NUM), s)
    if not m:
        return None
    return [Fr(x.strip()) for x in m.group(1).split(',')]


class Tag:
    pass


def parse_tag(body):
    """body = text after '@cert' up to '-/'.  Returns list of clause dicts and 'legacy' flag."""
    body = body.strip().strip('`').strip()
    if body.startswith('<'):  # prose describing the format
        return [], False
    clauses = []
    for i, part in enumerate(re.split(r'\s;\s', body)):
        f, lead = split_fields(part)
        if lead and 'file' not in f:
            # legacy: leading bare token is the file
            toks = [t for t in lead.split() if t not in ('verifier', 'copy')]
            f['file'] = toks[0]
            f['_legacy_file'] = True
            if len(toks) > 1 and 'key' not in f:
                f['key'] = toks[1]
        clauses.append(f)
    legacy = any(('lit' not in c or 'raw' not in c or 'dir' not in c or c.get('_legacy_file') or 'value' in c)
                 for c in clauses)
    return clauses, legacy


def scan_lean(path):
    """Yield (lineno, body, decl_text, field_name) for each @cert in one Lean file."""
    txt = open(path, encoding='utf-8').read()
    lines = txt.split('\n')
    offs = [0]
    for l in lines:
        offs.append(offs[-1] + len(l) + 1)
    for m in re.finditer(r'@cert\b', txt):
        op = txt.rfind('/-', 0, m.start())
        if op < 0 or txt.find('-/', op, m.start()) >= 0 or txt[op:op + 3] != '/--':
            continue
        end = txt.find('-/', m.end())
        if end < 0:
            continue
        if txt[m.end():m.end() + 1] == '`' and txt[m.start() - 1:m.start()] == '`':
            continue  # v40: the word `@cert` quoted in prose (e.g. "no `@cert` tag"), not a tag
        nxt = re.compile(r'@cert\b').search(txt, m.end(), end)
        body = txt[m.end():nxt.start() if nxt else end]  # v40: a second @cert in the same docstring starts its own tag
        if '`@cert' in txt[max(0, m.start() - 2):m.start() + 1] and body.rstrip().endswith('`'):
            body = body.rstrip()[:-1]
        lineno = txt.count('\n', 0, m.start()) + 1
        # declaration: lines after the comment end until blank line / next doc comment
        after = txt[end + 2:].split('\n')
        decl = []
        for j, l in enumerate(after):
            if j == 0:
                if l.strip():
                    decl.append(l)
                continue
            if not l.strip() or l.lstrip().startswith(('/--', '/-!', '--', 'end ', 'namespace', 'section')):
                break
            decl.append(l)
        dtxt = '\n'.join(decl)
        nm = re.match(r'\s*(?:theorem|lemma|def|abbrev|private\s+\w+)?\s*([\w.\']+)', dtxt)
        field = nm.group(1) if nm else '?'
        yield lineno, body, dtxt, field


def decl_literals(dtxt):
    """numeric literals of a declaration with (value, text, start, end)."""
    res = []
    for m in re.finditer(r'(?<![\w.₀-₉])(\d+\.?\d*(?:[eE][-+]?\d+)?)(?![\w])', dtxt):
        try:
            res.append((Fr(m.group(1)), m.group(1), m.start(), m.end()))
        except ValueError:
            pass
    return res


def infer_dir(dtxt, st, en):
    """Direction of a literal that is a direct operand of a relation: 'up' / 'down' / None
    (None for composite expressions such as `(1.27:R) * 1.1739e-4 <= 1.5e-4`)."""
    right, left = dtxt[en:], dtxt[:st]
    ml = re.search(r'([\u2264\u2265])\s*\(?\s*$', left)
    if ml:  # literal to the right of the relation
        return 'up' if ml.group(1) == '\u2264' else 'down'
    mr = re.match(r'\s*(?::\s*\u211d\s*)?\)?\s*([\u2264\u2265])', right)
    if mr:  # literal to the left: nothing but '(' may precede it inside its side of the relation
        side = re.split(r'[:,\u2264\u2265]', left)[-1]
        if re.fullmatch(r'[\s(|]*', side):
            return 'down' if mr.group(1) == '\u2264' else 'up'
    return None


_defcache = {}
def def_literals(leanfile, field, defname=None):
    """(UNITM_S1b / review R_UNITM_S1 R-2: a literal may carry a leading minus sign.) Literals assigned to `field` in a `field := <literal>` line of a `def ... where` block in the same
    directory as `leanfile` (layout of EIS: the tagged structure field has no literal, `eiC` holds it).
    Returns list of (Fr, defname, file)."""
    d = os.path.dirname(leanfile)
    if d not in _defcache:
        res = {}
        for fn in sorted(glob.glob(os.path.join(d, '*.lean'))):
            cur = None
            for l in open(fn, encoding='utf-8'):
                m = re.match(r'\s*(?:noncomputable\s+)?(?:def|abbrev|instance)\s+([\w.\']+)\b.*\bwhere\s*$', l)
                if m:
                    cur = m.group(1)
                    continue
                if cur and l.strip() and not l.startswith((' ', '\t', '--')):
                    cur = None
                m = re.match(r'\s+([\w\']+)\s*:=\s*(%s)\s*(?:--.*)?$' % r'-?\d+\.?\d*(?:[eE][-+]?\d+)?', l)
                if cur and m:
                    res.setdefault(m.group(1), []).append((Fr(m.group(2)), cur, os.path.basename(fn)))
        _defcache[d] = res
    out = _defcache[d].get(field, [])
    return [t for t in out if defname is None or t[1] == defname]


def rel_gap(a, b):
    try:
        import math
        return abs(math.log10(float(a) / float(b)))
    except Exception:
        return 99.0


# ----------------------------------------------------------------------------- checking
def fmt(x, n=7):
    return ('%.' + str(n) + 'g') % float(x)


def check_clause(c, dtxt, legacy, hint_dir, prim_kind, fallback_dir=None, leanfile=None, field=None):
    """Return dict(row) for one clause."""
    row = dict(status='OK', msg='', file=c.get('file'), key=c.get('key'), raw=None, lit=None, dir=c.get('dir'),
               kind=c.get('kind', prim_kind), path=None, pin=None, notes=[])
    if 'file' not in c or 'key' not in c:
        row.update(status='UNREADABLE', msg='tag has no file/key')
        return row
    path, note = locate(c['file'], hint_dir)
    if path is None:
        row.update(status='UNREADABLE', msg='certificate file not found')
        return row
    if note:
        row['notes'].append(note)
    row['path'] = path
    key = c['key']
    names = c.get('_tuple')
    try:
        if names and key.endswith('[*]'):  # wildcard copy of a {a,b,c} tuple key
            raws = []
            for nm in names:
                raws += read_raw(path, key[:-3] + '[' + nm + ']')
        else:
            raws = read_raw(path, key)
    except Exception as e:  # noqa
        row.update(status='UNREADABLE', msg='key not readable: %s' % (str(e)[:80],))
        return row
    row['raw'] = raws
    try:
        row['pin'], row['sha'] = pinned(path)
    except Exception:
        row['pin'] = None
    # literal(s)
    lits = parse_numtuple(c['lit']) if 'lit' in c else None
    dirn = c.get('dir')
    cands = decl_literals(dtxt)
    if lits is None:  # infer from the declaration
        n = len(raws)
        if n > 1:
            pick = cands[-n:]
            if len(pick) < n:
                row.update(status='UNREADABLE', msg='cannot infer %d literals from declaration' % n)
                return row
        else:
            if not cands:
                row.update(status='UNREADABLE', msg='no numeric literal in declaration')
                return row
            pick = [min(cands, key=lambda t: rel_gap(t[0], raws[0]))]
            if rel_gap(pick[0][0], raws[0]) > 1.0:
                row.update(status='UNREADABLE', msg='no literal within a factor 10 of raw (composite statement?)')
                return row
        lits = [p[0] for p in pick]
        if dirn is None:
            dirn = infer_dir(dtxt, pick[0][2], pick[0][3]) or (fallback_dir if len(pick) > 1 else None)
            if dirn is None:
                row['lit'] = lits
                row.update(status='UNREADABLE', msg='direction not inferable (composite or closed arithmetic)')
                return row
        row['inferred'] = True
    else:
        for L in lits:  # explicit lit must occur in the declaration, or in the def that supplies the field
            if not any(L == c2[0] or L == -c2[0] for c2 in cands):
                if leanfile and field and len(lits) == 1:
                    names = [field] + [x for x in re.findall(r"\bC\.([\w']+)", dtxt) if x != field]
                    dl = [t + (nm,) for nm in names for t in def_literals(leanfile, nm, c.get('def'))]
                    hit = next((t for t in dl if L == t[0]), None)
                    if hit:
                        row['notes'].append('lit via %s.%s (%s)' % (hit[1], hit[3], hit[2]))
                        continue
                    if dl:
                        row.update(status='FAIL', msg='lit %s does not occur in the Lean declaration, nor as the value of a field it uses (%s)' % (
                            L.text, ', '.join('%s=%s' % (t[3], t[0].text) for t in dl)))
                        row['lit'] = lits
                        return row
                row.update(status='FAIL', msg='lit %s does not occur in the Lean declaration' % L.text)
                row['lit'] = lits
                return row
        if dirn is None:
            row.update(status='UNREADABLE', msg='no dir=')
            return row
    row['lit'], row['dir'] = lits, dirn
    if dirn not in ('up', 'down', 'exact'):
        row.update(status='UNREADABLE', msg='dir must be up|down|exact')
        return row
    if len(lits) != len(raws):
        row.update(status='FAIL', msg='arity mismatch lit %d vs raw %d' % (len(lits), len(raws)))
        return row
    for R in raws:  # certificate's own direction (constants_v4 / arb 'bound') must agree with the tag
        cd = dirn != 'exact' and getattr(R, 'cdir', None) or {'lo': 'down', 'up': 'up'}.get(getattr(R, 'bound', None))
        if cd and cd != dirn:
            row['notes'].append('certificate says dir=%s' % cd)
            row.update(status='FAIL', msg='tag dir=%s but certificate dir=%s' % (dirn, cd))
            return row
    # recorded raw (new format) must lie in the certificate's interval (relative slack 1e-12)
    if 'raw' in c:
        rr = parse_numtuple(c['raw'])
        if rr is not None and len(rr) == len(raws):
            for a, b in zip(rr, raws):
                lo, hi = ends(b)
                sl = Fraction(1, 10 ** 12) * abs(b)
                if not (lo - sl <= a <= hi + sl):
                    row.update(status='FAIL', msg='recorded raw %s != certificate %s' % (a.text, b.text))
                    return row
    bad = []
    for L, R in zip(lits, raws):
        lo, hi = ends(R)
        if dirn == 'exact':
            X = exact_value(R)
            if not (lo == hi and X is not None and X == L):
                bad.append('lit %s != exact certified value %s of raw %s (dir=exact; compared as exact rationals)' % (
                    L.text, X, R.text))
            continue
        E = hi if dirn == 'up' else lo   # safe-side endpoint of the certified interval
        ok = (L >= E) if dirn == 'up' else (L <= E)
        if not ok:
            bad.append('lit %s %s the exact certified %s (raw text %s = %.20g)' % (
                L.text, '<' if dirn == 'up' else '>', 'double/endpoint', R.text, float(E)))
    if bad:
        row.update(status='FAIL', msg='; '.join(bad))
    return row


def check_tag_text(body, decl, leanfile=None, field=None):
    """Check one tag body against one declaration text; returns list of rows (used by the self-tests)."""
    clauses, legacy = parse_tag(body)
    rows, hint = [], None
    fb = next((c['dir'] for c in clauses if c.get('dir') in ('up', 'down')), None)
    mt = re.search(r'\{([^}]*)\}$', clauses[0].get('key', '')) if clauses else None
    for ci, c in enumerate(clauses):
        if ci > 0 and 'kind' not in c:
            c['kind'] = clauses[0].get('kind')
        if mt:
            c['_tuple'] = [x.strip() for x in mt.group(1).split(',')]
        r = check_clause(c, decl, legacy, hint, clauses[0].get('kind'), fb, leanfile, field)
        r['legacy'] = legacy
        if hint is None and r.get('path'):
            hint = os.path.dirname(r['path'])
        rows.append(r)
    return rows


def run(files, lean_dir=None):
    rows = []
    base_dir = lean_dir or LEAN_DIR
    for f in files:
        rel = os.path.relpath(f, base_dir).replace('\\', '/')
        for lineno, body, dtxt, field in scan_lean(f):
            clauses, legacy = parse_tag(body)
            if not clauses:
                continue
            prim = clauses[0]
            prim_kind = prim.get('kind')
            hint = None
            fb_dir = next((c['dir'] for c in clauses if c.get('dir') in ('up', 'down')), None)
            mt = re.search(r'\{([^}]*)\}$', prim.get('key', ''))
            for ci, c in enumerate(clauses):
                if ci > 0 and 'kind' not in c:
                    c['kind'] = prim_kind
                if mt:
                    c['_tuple'] = [x.strip() for x in mt.group(1).split(',')]
                r = check_clause(c, dtxt, legacy, hint, prim_kind, fb_dir, f, field)
                if hint is None and r.get('path'):
                    hint = os.path.dirname(r['path'])
                r.update(lean=rel, line=lineno, field=field, legacy=legacy, clause=ci, decl=dtxt,
                         body=body.strip(), tagpos=None)
                if legacy and r['status'] != 'FAIL':
                    pass
                rows.append(r)
    return rows


# ----------------------------------------------------------------------------- migration text
def migration(row, c_all=None):
    if not row['legacy']:
        return None
    if row['raw'] is None or row['lit'] is None:
        return ('MANUAL: %s:%d %s -- %s. Supply `file= key= raw= lit= dir= kind=` by hand '
                '(for a non-JSON file use key=re:<regex> with one capture group).' % (
                    row['lean'], row['line'], row['field'], row['msg']))
    rel = os.path.relpath(row['path'], ROOT).replace('\\', '/')
    key = row['key']
    if ' ' in key or '"' in key:
        key = '"' + key.replace('"', "'") + '"'
    def tup(v):
        return v[0].text if len(v) == 1 else '(' + ', '.join(x.text for x in v) + ')'
    return '@cert file=%s key=%s raw=%s lit=%s dir=%s kind=%s' % (
        rel, key, tup(row['raw']), tup(row['lit']), row['dir'] or '?', row['kind'] or 'c')


# ----------------------------------------------------------------------------- output
def table(rows, show_all=True):
    for r in rows:   # display the safe-side endpoint
        pass
    out = []
    hdr = '%-4s %-26s %-3s %-30s %-34s %-12s %-12s %-5s %-3s %s' % (
        'ST', 'lean', 'ln', 'field', 'certificate:key', 'raw', 'lit', 'dir', 'pin', 'ratio/notes')
    out.append(hdr)
    out.append('-' * len(hdr))
    for r in rows:
        raw = fmt(r['raw'][0]) if r['raw'] else '-'
        lit = fmt(r['lit'][0]) if r['lit'] else '-'
        if r['raw'] and len(r['raw']) > 1:
            raw += '+%d' % (len(r['raw']) - 1)
        ratio = ''
        if r['raw'] and r['lit'] and len(r['raw']) == len(r['lit']) and r['raw'][0] != 0 and r['dir']:
            ratio = 'x%.4g' % (float(r['lit'][0]) / float(r['raw'][0]))
        cert = os.path.basename(r['file'] or '?') + ':' + (r['key'] or '?')
        pin = {True: 'Y', False: 'N', None: '-'}[r.get('pin')]
        note = ' '.join([ratio, 'LEGACY' if r['legacy'] else '', r['msg']] + r['notes']).strip()
        out.append('%-4s %-26s %-3d %-30s %-34s %-12s %-12s %-5s %-3s %s' % (
            r['status'][:4], r['lean'][:26], r['line'], r['field'][:30], cert[:34], raw, lit, r['dir'] or '-', pin, note))
    return '\n'.join(out)


def markdown(rows):
    L = ['| Lean file:line | field | certificate (path) | key | raw | Lean literal | dir | kind | margin | sha256 pinned |',
         '|---|---|---|---|---|---|---|---|---|---|']
    for r in rows:
        if not r['raw'] or not r['lit']:
            continue
        raw = ', '.join(x.text for x in r['raw'])
        lit = ', '.join(x.text for x in r['lit'])
        mg = ''
        if len(r['raw']) == 1 and r['raw'][0] != 0:
            mg = '%.4g' % (float(r['lit'][0]) / float(r['raw'][0]))
        key = (r['key'] or '').replace('|', '\\|')
        L.append('| %s:%d | `%s` | `%s` | `%s` | %s | %s | %s | %s | %s | %s |' % (
            r['lean'], r['line'], r['field'], os.path.relpath(r['path'], ROOT).replace('\\', '/'), key, raw, lit, r['dir'],
            r['kind'] or '', mg, {True: 'yes', False: 'no', None: '?'}[r.get('pin')]))
    return '\n'.join(L) + '\n'


def main(argv=None):
    global ROOT, _manifest_txt
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=None)
    ap.add_argument('--lean-dir', default=None)
    ap.add_argument('--markdown')
    ap.add_argument('--migrate')
    ap.add_argument('--strict', action='store_true')
    ap.add_argument('--require-pin', action='store_true')
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--manifest', action='append', default=[],
                    help='v40: extra manifest file(s) (absolute path, or relative to the root) consulted by --require-pin')
    a = ap.parse_args(argv)
    for mf in a.manifest:
        MANIFESTS.append(os.path.abspath(mf))
        _manifest_txt = None
    if a.root:
        ROOT = os.path.abspath(a.root)
        _manifest_txt = None
    lean_dir = a.lean_dir or os.path.join(ROOT, 'lean', 'CWFlow', 'Hairclip')
    if a.selftest:
        import unittest
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import test_numerics_table
        r = unittest.main(module=test_numerics_table, argv=['x'], exit=False)
        return 0 if r.result.wasSuccessful() else 1
    files = sorted(glob.glob(os.path.join(lean_dir, '**', '*.lean'), recursive=True))
    rows = run(files, lean_dir)
    print(table(rows))
    nfail = sum(r['status'] == 'FAIL' for r in rows)
    nunr = sum(r['status'] == 'UNREADABLE' for r in rows)
    nleg = sum(1 for r in rows if r['legacy'])
    nunp = sum(1 for r in rows if r.get('pin') is False)
    for r in rows:
        if r['status'] in ('FAIL', 'UNREADABLE'):
            print('%s: %s:%d %s: %s' % (r['status'], r['lean'], r['line'], r['field'], r['msg']))
    print('\nSUMMARY: %d cert rows (%d tags), %d OK, %d FAIL, %d UNREADABLE, %d legacy (need migration), '
          '%d file(s) not pinned' % (len(rows), len({(r['lean'], r['line']) for r in rows}),
                                     sum(r['status'] == 'OK' for r in rows), nfail, nunr, nleg, nunp))
    if a.markdown:
        open(a.markdown, 'w', encoding='utf-8').write(markdown(rows))
        print('markdown written:', a.markdown)
    if a.migrate or nleg:
        seen, out = set(), []
        for r in rows:
            if r['legacy'] and (r['lean'], r['line']) not in seen:
                seen.add((r['lean'], r['line']))
                grp = [x for x in rows if (x['lean'], x['line']) == (r['lean'], r['line'])]
                out.append('%s:%d  field %s\n  OLD: %s' % (r['lean'], r['line'], r['field'], ' '.join(r['body'].split())))
                for x in grp:
                    mg = migration(x) or '?'
                    ver = ''
                    if mg.startswith('@cert') and x['status'] != 'UNREADABLE':
                        rr = check_tag_text(mg[len('@cert '):], x['decl'])[0]
                        ver = '   [new form re-checked: %s]' % rr['status']
                    out.append('  NEW: ' + mg + ver + ('   [%s]' % x['msg'] if x['msg'] else '') +
                               ('   [' + '; '.join(x['notes']) + ']' if x['notes'] else ''))
        if a.migrate:
            open(a.migrate, 'w', encoding='utf-8').write('\n'.join(out) + '\n')
            print('migration list written:', a.migrate)
    code = 1 if (nfail or nunr) else 0
    if a.strict and nleg:
        code = 1
    if a.require_pin and nunp:
        code = 1
    return code


if __name__ == '__main__':
    sys.exit(main())
