"""Small sympy -> Lean 4 (ℝ) printer for the WP-20-S2 generators.
Integer powers -> `^n` (negative: `(·)⁻¹`), half-integer powers -> `Real.sqrt` powers, rationals -> `(p / q : ℝ)`.
Raises on anything else (no rpow, no floats)."""
import sympy as sp


class LeanPrinter(sp.printing.str.StrPrinter):
    def _print_Rational(self, e):
        return '(%d / %d : ℝ)' % (e.p, e.q)

    def _print_Integer(self, e):
        return '(%d : ℝ)' % e.p

    def _print_Float(self, e):
        raise ValueError('float in expression')

    def _print_Symbol(self, e):
        return e.name

    def _print_Mul(self, e):
        num, den = [], []
        for f in sp.Mul.make_args(e):
            b, ex = f.as_base_exp()
            if ex.is_Rational and ex < 0:
                den.append(sp.Pow(b, -ex, evaluate=False) if ex != -1 else b)
            else:
                num.append(f)
        ns = ' * '.join('(%s)' % self._print(f) for f in num) if num else '(1 : ℝ)'
        if not den:
            return ns
        ds = ' * '.join('(%s)' % self._print(f) for f in den)
        return '(%s) / (%s)' % (ns, ds)

    def _print_Add(self, e, order=None):
        return ' + '.join('(%s)' % self._print(t) for t in sp.Add.make_args(e))

    def _print_Pow(self, e, rational=False):
        b, ex = e.as_base_exp()
        bb = '(%s)' % self._print(b)
        if ex.is_Integer:
            n = int(ex)
            return '%s ^ %d' % (bb, n) if n > 0 else '(%s ^ %d)⁻¹' % (bb, -n)
        if ex.is_Rational and ex.q == 2:
            n = int(ex.p)
            base = '(Real.sqrt %s)' % bb
            return '%s ^ %d' % (base, n) if n > 0 else '(%s ^ %d)⁻¹' % (base, -n)
        raise ValueError('power %s' % ex)


def lean(e):
    return LeanPrinter().doprint(e)
