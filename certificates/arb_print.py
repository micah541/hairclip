"""Exact-rational SymPy code printer and lambdify wrapper for python-flint `arb`.

Fixes the five upstream `sp.lambdify` rational-float bugs where SymPy's default
`PythonCodePrinter` emits Python `p/q` float division (or `0.5` powers) before
values reach `arb(...)`.
"""
import re
import sympy as sp
from sympy.printing.pycode import PythonCodePrinter
from flint import arb


def ipow(a, n):
    """Exact integer power of an `arb` (uses multiplication, never `**`, so balls containing 0 work)."""
    n = int(n)
    if n < 0:
        return arb(1) / ipow(a, -n)
    if n == 0:
        return arb(1)
    r = arb(1)
    b = a if isinstance(a, arb) else arb(a)
    while n > 0:
        if n & 1:
            r = r * b
        n >>= 1
        if n:
            b = b * b
    return r


class ArbPrinter(PythonCodePrinter):
    """SymPy code printer emitting exact `arb(...)` rationals and `ipow`/`sqrt` powers."""

    def __init__(self, settings=None):
        s = dict(settings or {})
        uf = dict(s.get("user_functions") or {})
        for fn in ("sin", "cos", "tan", "sec", "sqrt", "exp", "log"):
            uf.setdefault(fn, fn)
        s["user_functions"] = uf
        super().__init__(s)

    def _module_format(self, fqn, register=True):
        if fqn.startswith("math."):
            return fqn[len("math."):]
        return super()._module_format(fqn, register=register)

    def _print_Rational(self, expr):
        if expr.q == 1:
            return f"arb({int(expr.p)})"
        return f"(arb({int(expr.p)})/arb({int(expr.q)}))"

    def _print_Half(self, expr):
        return "(arb(1)/arb(2))"

    def _print_Float(self, expr):
        raise ValueError(f"ArbPrinter refuses floating-point literal {expr!r}")

    def _print_Pow(self, expr, rational=False):
        b, e = expr.base, expr.exp
        if e.is_Integer:
            n = int(e)
            if n == 0:
                return "arb(1)"
            if n == 1:
                return f"({self._print(b)})"
            return f"ipow({self._print(b)}, {n})"
        if e.is_Rational and e.q == 2:
            p = int(e.p)
            if p == 1:
                return f"sqrt({self._print(b)})"
            if p == -1:
                return f"(arb(1)/sqrt({self._print(b)}))"
            return f"ipow(sqrt({self._print(b)}), {p})"
        if e.is_Rational:
            return f"({self._print(b)})**({self._print_Rational(e)})"
        return super()._print_Pow(expr)


_RAW_INT_DIV_BOTH = re.compile(r"(?<!arb\()\b\d+\s*/\s*\d+\b")
_RAW_INT_DIV_RIGHT = re.compile(r"/\s*\d+\b")


def assert_no_raw_int_div(code: str) -> None:
    """Assert that printed code contains no raw integer division `/` on raw integer literals without `arb(...)`."""
    if _RAW_INT_DIV_BOTH.search(code) or _RAW_INT_DIV_RIGHT.search(code):
        raise AssertionError(f"Raw integer division detected in ArbPrinter output: {code}")


def lambdify_arb(args, expr, extra_funcs=None):
    """Compile a SymPy expression `expr` to a Python callable operating on `flint.arb`."""
    code = ArbPrinter().doprint(expr)
    assert_no_raw_int_div(code)
    mods = [{
        "arb": arb,
        "ipow": ipow,
        "sqrt": lambda a: arb(a).sqrt(),
        "sin": lambda a: arb(a).sin(),
        "cos": lambda a: arb(a).cos(),
        "tan": lambda a: arb(a).tan(),
        "sec": lambda a: arb(1) / arb(a).cos(),
        "exp": lambda a: arb(a).exp(),
        "log": lambda a: arb(a).log(),
        **(extra_funcs or {}),
    }]
    return sp.lambdify(args, expr, modules=mods, printer=ArbPrinter)


def _selftest():
    x, y = sp.symbols("x y")
    pr = ArbPrinter()
    assert pr.doprint(sp.Rational(1, 2)) == "(arb(1)/arb(2))"
    assert pr.doprint(sp.S.Half) == "(arb(1)/arb(2))"
    assert pr.doprint(sp.Rational(3, 7)) == "(arb(3)/arb(7))"
    assert pr._print_Rational(sp.Integer(5)) == "arb(5)"
    assert pr.doprint(x ** sp.Rational(3, 2)) == "ipow(sqrt(x), 3)"
    assert pr.doprint(x ** (-sp.Rational(5, 2))) == "ipow(sqrt(x), -5)"
    assert pr.doprint(x ** (-2)) == "ipow(x, -2)"
    assert "0.5" not in pr.doprint(sp.sqrt(x) + sp.S.Half + x ** sp.Rational(3, 2))

    # Verify negative check catches raw integer division
    for bad in ("1/2", "3 / 7", "(x + 1)/2"):
        try:
            assert_no_raw_int_div(bad)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"Expected assert_no_raw_int_div to reject {bad!r}")

    f = lambdify_arb((x, y), sp.Rational(3, 7) * sp.sin(x) + sp.S.Half * y ** sp.Rational(3, 2) + sp.sec(x))
    res = f(arb(1) / 3, arb(4))
    ref = (arb(3) / arb(7)) * (arb(1) / 3).sin() + (arb(1) / arb(2)) * arb(8) + arb(1) / (arb(1) / 3).cos()
    assert res.overlaps(ref) and abs(res - ref).upper() < arb("1e-14")

    # Intervals containing 0 must evaluate cleanly via ipow
    g = lambdify_arb((x,), (1 - x) ** 2 + x ** 3)
    gv = g(arb(0, 0.25))
    assert gv.is_finite() and gv.contains(arb(1))
    print("arb_print.py selftest: OK")


if __name__ == "__main__":
    _selftest()
