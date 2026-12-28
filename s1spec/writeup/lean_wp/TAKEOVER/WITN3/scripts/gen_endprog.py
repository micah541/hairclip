# builds c6ray3.py from c6ray2.py and c6cyl3.py from c6cyl2.py (list of replacements)
def mk(src,dst,subs,head):
    s=open(src).read()
    for a,b in subs:
        assert s.count(a)>=1,(dst,a,s.count(a)); s=s.replace(a,b)
    i=s.index('"""');j=s.index('"""',i+3)+3; body=s[j:]
    assert 'JT' not in body and 'JP' not in body and "1e-28" not in body, dst
    open(dst,'w').write('"""'+head+'"""'+body)
PD = [("ck = Chk()","ck = ChkR()"),("lambda: up(v, d)); le(nm, v, r_)","lambda: up(v * PADF, d)); le(nm, v, r_)"),("lambda: dn(v, d)); le(nm, r_, v)","lambda: dn(v / PADF, d)); le(nm, r_, v)")]
mk('c6ray2.py','c6ray3.py',PD+[
("import math\n","import math\nfrom posch import Chain, PADF, ChkR\n"),("EPS = 1e-6; JT = arb('1e-28');","EPS = 1e-6;"),("c6tipE_table","c6tipG_table"),
("yBt = lambda e, x: ((E.g(e, x) - acb(q0, 0)) * er).real                                      # yB(x)\ndef yB(x): x = arb(x); e = E.idx(float(x)); return yBt(e, x)\n",
"""yBt = lambda e, x: ((E.g(e, x) - acb(q0, 0)) * er).real                                      # only for the choice of the table numbers Y
plan = None
if MODE == 'make':
    st_ = []; x_ = 0.
    while x_ < float(C[0][0]) - 1e-9: e_ = E.idx(x_ + 1e-9); st_.append((x_, e_)); x_ = min(x_ + .125, E.xl[e_ + 1], float(C[0][0]))
    pt_ = [a_ for a_, _ in st_[1:]] + [float(C[0][0])]; o_ = 1e-3; plan = [(arb(b_), arb(a_) - o_, arb(b_) + o_, e_) for (a_, e_), b_ in zip(st_, pt_)] + [(arb(float(b_)), arb(float(a_)) - 2 * EPS, arb(float(b_)) + 2 * EPS, e_) for a_, b_, e_ in C]
CH = Chain(E, tb_, ck, 3, plan); of = int(tb_.s('o', lambda: str(len(plan) - len(C)))); ck.ok('oN', len(C) - 1 + of <= CH.N)
def yb(x, s, k=None):
    \"\"\"YUp (s = 1), YLo (s = -1): bound of yB(x) from cell k (default: the first chain cell that contains x)\"\"\"
    x = arb(x); k = CH.cells_of(x)[0] if k is None else k; assert CH.inJ(k, x); return ((CH.g(k, x) - acb(q0, 0)) * er).real + s * CH.c[k]['eg']
"""),
("""    I = ball(xl[i], xh[i]); v = arb(0)
    for ee in {E.idx(xl[i]), e, E.idx(xh[i])}: v = v.max(abs(E.th(ee, I) - be).upper())
""","""    I = ball(xl[i], xh[i]); ck.ok('xJ', CH.inJ(i + of, arb(xl[i])) and CH.inJ(i + of, arb(xh[i])), i); v = (abs(CH.th(i + of, I) - be) + CH.c[i + of]['eps'][0]).upper()
"""),
("ER.U(0, xl[i], xh[i]) + JT)","ER.U(0, xl[i], xh[i]))"),
("le('y0', JT + yB(X0)","le('y0', yb(X0, 1)"),("yB(XL) - JT -","yb(XL, -1) -"),("yB(X1) - JT -","yb(X1, -1) -"),
("le('lo', yB(xl[i]) + JT +","le('lo', yb(xl[i], 1, i + of) +"),("yB(xh[i]) - JT -","yb(xh[i], -1, i + of) -"),
("    JP = (kbd(4, xl[i] - 1e-3) * 2 * (3 * arb(EPS)) ** 2).upper(); I = ball","    zc = CH.c[i + of]; ej = zc['eps']; eg = zc['eg']; ge = acb(z1 * eg, z1 * eg); I = ball"),
("gm = E.g(e, m)\n","gm = CH.g(i + of, m) + ge\n"),
("ph = E.th(e, xs) - be","ph = CH.th(i + of, xs) - be"),("gm + e_i(E.th(e, I)) * (arb(0, 1) * r)","gm + e_i(CH.th(i + of, I)) * (arb(0, 1) * r)"),
("v_ = [(JT + sum(","v_ = [(sum("),("p0 = arb(d[0]) + JT;","p0 = arb(d[0]) + ej[0];"),("(arb(d[j]) + JP)","(arb(d[j]) + ej[j])"),
("yc = ball(Y[i], Y[i + 1]); K_ = [L ** (j + 1) * E.kap(e, I, j) for j in range(3)];","ye = (2 * eg / Ll).upper(); yc = ball(Y[i] - ye, Y[i + 1] + ye); K_ = [L ** (j + 1) * CH.th(i + of, I, j + 1) for j in range(3)];"),
("    for j in range(4):\n        MR","    q2_ = 1 + t * t; qq = q2_.sqrt(); h2 = q2_ * qq * K_[0]; h3 = q2_ ** 2 * (K_[1] + 3 * K_[0] ** 2 * t); h4 = q2_ ** 2 * qq * (K_[2] + 10 * K_[0] * K_[1] * t + 12 * K_[0] ** 3 * t * t + 3 * K_[0] ** 3 * q2_); Uy = (yc.log() * PE).exp() * CU * al / yc\n    dy_ = [abs(w - PE ** (j + 1) * Uy).upper() for j, w in enumerate((arb(0), h2, h2 + 2 * h3 * yc, h2 + 6 * h3 * yc + 3 * h4 * yc ** 2))]                                   # d rayZ / dy at the jets of thP\n    v_ = [(v + w * ye).upper() for v, w in zip(v_, dy_)]\n    for j in range(4):\n        MR"),
("RayD (P2W3/Ray.lean)","RayG (P2W5/EndG.lean)")],
"""[cert] The structure `RayG` (P2W5/EndG.lean), clause by clause, on the table READ from the file (tab.py).   usage: c6ray3.py make TABLE | check TABLE RESULT   (after c6tip4.py; derived from c6ray2.py)
Against c6ray2.py: the position chain (posch.py: `PosD`, 3 derivatives; ray cell i = chain cell i + o) is part of the table; y0 yL y1 lo hi from the explicit position (YUp, YLo); psi and val with the polynomial thP of the cell and
its errors eps_j; in val the coordinate y is free within eg/(L - R) (ye = 2 eg/(L - R): the arc with angle thP, used for the series, is itself within eg of gP).  No JT, JP.""")
mk('c6cyl2.py','c6cyl3.py',PD+[("c6tipE_table","c6tipG_table"),("c6ray_table","c6rayG_table"),("from c6cyl import Hp, Rp\n","from c6cyl import Hp, Rp\nfrom posch import Chain, PADF, ChkR\n"),
("def yB(x): e = E.idx(x); return ((E.g(e, arb(x)) - xc) * er).real\n","CH = Chain(E, RAY, ck, 3); q0c = P[0]                                                          # the chain of the ray table, all clauses of `PosD` evaluated again\ndef yb(x): k = CH.cells_of(x)[0]; return ((CH.g(k, x) - acb(q0c, 0)) * er).real + CH.c[k]['eg']\n"),
("yB(ar(a)) + arb('1e-28')","yb(ar(a))"),("UCert, CylD (P2W3/Cyl.lean)","UCert (P2W3/Cyl.lean), CylG (P2W5/EndG.lean)")],
"""[cert] The structures `UCert` (P2W3/Cyl.lean) and `CylG` (P2W5/EndG.lean), clause by clause, on the tables READ from the files c6U_table.json (utab2.py) and TABLE (tab.py).   usage: c6cyl3.py make TABLE | check TABLE RESULT
(after c6tip4.py, c6ray3.py; derived from c6cyl2.py).  Against c6cyl2.py: yK, yC, yF from the explicit position of the chain of the ray table (YUp).""")
