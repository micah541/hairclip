"""WP-23a: witnesses for SA_leaf_statement parts 1-2 (exact rationals; decimal witnesses, 22 sig. digits, outward)."""
import sys
sys.argv = ['x']
exec(open('/home/claude/s1spec/writeup/lean_wp/WP23a/tools/leaf_witness.py').read().split('# ---- parts 4, 5')[0].split('E, C0, C1, W, oh = run(N2sup')[0])
from decimal import Decimal, ROUND_CEILING
def up(x, d=22):
    D = Decimal(x.numerator) / Decimal(x.denominator)
    q = D.quantize(Decimal(10) ** (D.adjusted() - d + 1), rounding=ROUND_CEILING)
    v = Fr(q); assert v >= x; return v, ('%E' % q).replace('E', 'e') if False else format(q, 'e')
def lit(v): return format(Decimal(v.numerator) / Decimal(v.denominator), 'e') if v.denominator & (v.denominator - 1) == 0 or True else None
res = {}
for name, Nb in [('sup', N2sup), ('ref4', N2ref4)]:
    oh = [sum(kap[j][k] * Nb[k] for k in range(3)) for j in range(3)]
    b = []; rows = []
    for j in range(3):
        coup = sum(Gh[j][k] * e28 * b[k][0] for k in range(j))
        A = HO[j] + Dsrc[j] + (coup + oh[j]) / gp[j]
        Ab = up(A); f = up(sqrt_up(F2[j], 40)); w = up(sqrt_up(Ab[0] + F2[j] / gp[j]**2, 40))
        assert F2[j] <= f[0]**2 and Ab[0] + F2[j] / gp[j]**2 <= w[0]**2
        R = Ab[0] + 2 * (F2[j] / gp[j]**2) + 2 * (f[0] / gp[j]) * w[0]
        bj = up(R); assert R <= bj[0]
        b.append(bj); rows.append((Ab, f, w, bj))
    C0 = [(b[k][0] + Dsrc[k]) / (r[k] * ac) for k in range(3)]
    C1 = [(2 * F2[k] / gp[k] + sum(Gh[k][i] * e28 * b[i][0] for i in range(k)) + oh[k] + Ds[k]) / (r[k] * ac) for k in range(3)]
    res[name] = (rows, C0, C1)
    print(name)
    for j, (Ab, f, w, bj) in enumerate(rows): print(' j=%d Ab=%s f=%s w=%s b=%s' % (j, Ab[1], f[1], w[1], bj[1]))
    print(' C0', [float(c) for c in C0], 'C1', [float(c) for c in C1])
t = res['sup']
assert t[0][0][3][0] <= Fr('1.2004e-6') and t[0][1][3][0] <= Fr('1.0442e-4') and t[0][2][3][0] <= Fr('0.056789')
assert t[1][0] <= Fr('1.1328e-6') and t[1][1] <= Fr('1.6626e-4') and t[2][0] <= Fr('1.5226e-9') and t[2][1] <= Fr('5.5258e-8')
t = res['ref4']; assert t[1][2] <= Fr('116.3593') and t[2][2] <= Fr('0.2605999')
print('ALL OK; margins C0_2 %.10f C1_2 %.10f' % (float(Fr('116.3593') / t[1][2]), float(Fr('0.2605999') / t[2][2])))
import json
json.dump({n: [[x[1] for x in row] for row in res[n][0]] for n in res}, open('/home/claude/s1spec/writeup/lean_wp/WP23a/tools/leaf_lits.json', 'w'), indent=1)
