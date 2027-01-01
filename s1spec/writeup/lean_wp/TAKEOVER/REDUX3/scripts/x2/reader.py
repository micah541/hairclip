"""EXPORT2 reader of the file written by lean Hairclip/Export2/Run.lean.  No formula is typed here.
Exp(fn).hyp[name], .df[name], .eqn[name] (list), .prop[name], .data[name], .ctor[name]=(struct,k), .prj[name]=(struct,i,k), .prim, .inst, .choice.
Any line of an unknown kind, a duplicate, a missing `@@end` line or a wrong line count is an error."""
import re, hashlib, sys
sys.setrecursionlimit(100000)
TOK = re.compile(r'[()]|[^\s()]+')
def parse(s):
    st = [[]]
    for m in TOK.finditer(s):
        t = m.group()
        if t == '(': st.append([])
        elif t == ')': x = st.pop(); st[-1].append(tuple(x))
        else: st[-1].append(sys.intern(t))
    if len(st) != 1 or len(st[0]) != 1: raise ValueError('syntax ' + s[:80])
    return st[0][0]
class Exp:
    def __init__(s, fn):
        b = open(fn, 'rb').read(); s.sha = hashlib.sha256(b).hexdigest(); L = b.decode().split('\n')
        if L[-1] != '' or L[-2].split() != ['@@end', str(len(L) - 2)]: raise ValueError('file is not complete')
        s.hyp, s.df, s.eqn, s.prop, s.data, s.ctor, s.prj, s.ind, s.assumed = {}, {}, {}, {}, {}, {}, {}, {}, []; s.prim, s.inst, s.choice, s.skip, s.thm = [], [], [], [], []
        def put(d, n, v):
            if n in d: raise ValueError('duplicate ' + n)
            d[n] = v
        for l in L[:-2]:
            k, r = l.split(' ', 1)
            if k in ('@@hyp', '@@def', '@@prop', '@@data'): n, e = r.split(' ', 1); put({'h': s.hyp, 'd': s.df, 'p': s.prop, 'a': s.data}['a' if k == '@@data' else k[2]], n, parse(e))
            elif k == '@@ind': n, p, c = r.split(' ', 2); put(s.ind, n, (int(p), c.split()))
            elif k in ('@@eqn', '@@eqna'):
                n, i, e = r.split(' ', 2); q = s.eqn.setdefault(n, [])
                if int(i) != len(q): raise ValueError('equations ' + n)
                q.append(parse(e))
                if k == '@@eqna': s.assumed.append((n, int(i)))
            elif k == '@@prj': n, t, i, p = r.split(); put(s.prj, n, (t, int(i), int(p)))
            elif k == '@@ctor': n, t, p = r.split(); put(s.ctor, n, (t, int(p)))
            elif k in ('@@prim', '@@inst', '@@choice', '@@skip', '@@theorem'): dict(prim=s.prim, inst=s.inst, choice=s.choice, skip=s.skip, theorem=s.thm)[k[2:]].append(r)
            else: raise ValueError('line ' + l[:60])
NS = 'CWFlow.Hairclip.'
def short(n): return n[len(NS):] if n.startswith(NS) else n
OP = {'HAdd.hAdd': '+', 'HSub.hSub': '-', 'HMul.hMul': '*', 'HDiv.hDiv': '/', 'HPow.hPow': '^'}
def pp(e):
    """infix form for reading only"""
    if isinstance(e, str): return short(e)
    h = e[0]
    if isinstance(h, tuple): return pp(('@',) + e)
    if h == 'num': return e[2] if e[1] in ('Real', 'Nat') else f'{e[2]}:{pp(e[1])}'
    if h == 'nat': return e[1]
    if h == 'sci': return f'{e[2]}e-{e[4]}' if e[3] == 'true' else f'{e[2]}e{e[4]}'
    if h in OP and len(e) == 6: return f'({pp(e[4])} {OP[h]} {pp(e[5])})'
    if h == 'LE.le' and len(e) == 4: return f'({pp(e[2])} <= {pp(e[3])})'
    if h == 'LT.lt' and len(e) == 4: return f'({pp(e[2])} < {pp(e[3])})'
    if h == 'Eq': return f'({pp(e[2])} = {pp(e[3])})'
    if h == 'Neg.neg' and len(e) == 3: return f'-{pp(e[2])}'
    if h == 'abs' and len(e) == 3: return f'|{pp(e[2])}|'
    if h == 'And': return f'{pp(e[1])} & {pp(e[2])}'
    if h == 'imp': return f'[{pp(e[1])} => {pp(e[2])}]'
    if h in ('fun', 'all', 'pi'): return f'({ {"fun": "\\", "all": "ALL ", "pi": "PI "}[h]}{e[1]}:{pp(e[2])}. {pp(e[3])})'
    if h in ('Real.sqrt', 'Real.exp', 'Real.sin', 'Real.cos'): return f'{h[5:]}({pp(e[1])})'
    if h in ('Nat.cast', 'Int.cast', 'Rat.cast'): return f'^{pp(e[2])}'
    if h == 'Membership.mem': return f'({pp(e[4])} in {pp(e[3])})'
    if h == 'Set.Icc': return f'[{pp(e[2])},{pp(e[3])}]'
    if h == 'Exists': return f'EX {pp(e[2])}'
    if h == 'list': return f'list<{len(e) - 2}>'
    if h == 'fields': return '{\n' + '\n'.join(f'   {f[0]} : {pp(f[1])}' for f in e[1:]) + '}'
    return '(' + ' '.join(pp(z) for z in e) + ')'
if __name__ == '__main__':
    x = Exp(sys.argv[1]); print(x.sha, {k: len(getattr(x, k)) for k in ('hyp', 'df', 'eqn', 'prop', 'data', 'ctor', 'prj', 'prim', 'inst', 'choice')})
    with open(sys.argv[2], 'w') as f:
        for k in ('hyp', 'prop', 'data', 'df', 'eqn'):
            for n, e in getattr(x, k).items():
                for q in (e if k == 'eqn' else [e]):
                    t = pp(q); f.write(f'== {k} {short(n)} {t if len(t) < 30000 else t[:600] + " ..."}\n')
