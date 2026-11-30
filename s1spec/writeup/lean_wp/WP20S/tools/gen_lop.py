#!/usr/bin/env python3
"""gen_lop.py -- WP-20-S (1): generate CWFlow/Hairclip/E02S/LopDeriv.lean, the proof of `Lop = dF(0)`.

Reads the seven coefficient bodies c000..c300 from GraphOpDefs.lean (verbatim text), parses each with Python's ast
(same precedence/associativity as Lean for + - * / ^ and unary -), and emits for each a generic lemma

    HasDerivAt (fun e => cIJL (J e) (A e) k m p q (U0 e) (U1 e)) <value> 0

for arbitrary curves J A U0 U1 with J 0 = A 0 = 1, U0 0 = U1 0 = 0, proved by a HasDerivAt term that mirrors the
expression tree (leaves hJ hA hU0 hU1 / hasDerivAt_const), closed by `congr_deriv` + simp + ring.
The value is computed by sympy (chain rule at (Ji, al, u0, u1) = (1, 1, 0, 0)); Lean re-checks it.
The assembly theorem `Lop_eq_deriv_Fgr_zero` is written by hand below (template).
usage: nice -n 19 python3 gen_lop.py OUT.lean
"""
import ast, re, sys, hashlib
import sympy as sp

DEFS = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/GraphOpDefs.lean'
NAMES = ['c000', 'c001', 'c010', 'c100', 'c110', 'c200', 'c300']
src = open(DEFS, encoding='utf-8').read()
bodies = {}
for n in NAMES:
    m = re.search(r'def %s \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n\s*(.+)\n' % n, src)
    assert m, n
    bodies[n] = m.group(1).strip()

Ji, al, k, m_, p, q, u0, u1, jp, ap, d0, d1 = sp.symbols('Ji al k m p q u0 u1 jp ap d0 d1')
SYM = dict(Ji=Ji, al=al, k=k, m=m_, p=p, q=q, u0=u0, u1=u1)
LEAF = {'Ji': ('J', 'hJ'), 'al': ('A', 'hA'), 'u0': ('U0', 'hU0'), 'u1': ('U1', 'hU1')}
CONST = {'k', 'm', 'p', 'q'}


def to_sym(node):
    if isinstance(node, ast.BinOp):
        a, b = to_sym(node.left), to_sym(node.right)
        return {ast.Add: a + b, ast.Sub: a - b, ast.Mult: a * b, ast.Div: a / b, ast.Pow: a ** b}[type(node.op)]
    if isinstance(node, ast.UnaryOp):
        return -to_sym(node.operand)
    if isinstance(node, ast.Constant):
        return sp.Integer(node.value)
    if isinstance(node, ast.Name):
        return SYM[node.id]
    raise ValueError(node)


def is_const(node):
    """subtree without J, A, U0, U1"""
    return all(not (isinstance(x, ast.Name) and x.id in LEAF) for x in ast.walk(node))


def lean_expr(node):
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            return '(%s ^ %d)' % (lean_expr(node.left), node.right.value)
        op = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*', ast.Div: '/'}[type(node.op)]
        return '(%s %s %s)' % (lean_expr(node.left), op, lean_expr(node.right))
    if isinstance(node, ast.UnaryOp):
        return '(-%s)' % lean_expr(node.operand)
    if isinstance(node, ast.Constant):
        return '(%d : ℝ)' % node.value
    if isinstance(node, ast.Name):
        return node.id


def term(node):
    """HasDerivAt term for the subtree (as a function of e)."""
    if is_const(node):
        return '(hasDerivAt_const (0 : ℝ) %s)' % lean_expr(node)
    if isinstance(node, ast.Name):
        return LEAF[node.id][1]
    if isinstance(node, ast.UnaryOp):
        return '(%s).neg' % term(node.operand)
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            assert isinstance(node.right, ast.Constant)
            return '((%s).pow %d)' % (term(node.left), node.right.value)
        if isinstance(node.op, ast.Div):
            if is_const(node.right):
                return '((%s).div_const %s)' % (term(node.left), lean_expr(node.right))
            return '((%s).div %s (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hA0]; norm_num))' % (term(node.left), term(node.right))
        op = {ast.Add: 'add', ast.Sub: 'sub', ast.Mult: 'mul'}[type(node.op)]
        return '((%s).%s %s)' % (term(node.left), op, term(node.right))
    raise ValueError(node)


def lean_poly(e):
    s = sp.sstr(sp.expand(e)).replace('**', '^')
    for a, b in (('jp', "j'"), ('ap', "a'"), ('d0', "v0"), ('d1', "v1")):
        s = re.sub(r'\b%s\b' % a, b, s)
    return s


out = []
H = hashlib.sha256(open(DEFS, 'rb').read()).hexdigest()
out.append('''import CWFlow.Hairclip.GraphOpAlgebra

/-!
# WP-20-S (1): `L` is the linearisation of the graph operator at the zero jet (`R_WP15_16` F1)

GENERATED (coefficient lemmas) by `writeup/lean_wp/WP20S/tools/gen_lop.py` from the definitions `c000 … c300` of
`GraphOpDefs.lean` (sha256 `%s…`, read verbatim; nothing there changes). Each coefficient lemma is a
`HasDerivAt` term that mirrors the expression tree of the definition; its value was computed by sympy and is re-checked
here by `ring`. The three theorems at the end are the statements proposed in `R_WP15_16/REVIEW.md` §3:

* `Lop_eq_deriv_Fgr_zero`: `d/dε F(k, m, p, q; εW₀, …, εW₄)|_{ε=0} = Lop(k, m, p, q; W₀, …, W₄)`;
* `LAt_eq_deriv_FAt_zero`: the function-level form `d/dε F(εw)(x)|_{ε=0} = (Lw)(x)` (no regularity of `w` needed);
* `Nop_zero_hasDerivAt`: `N` at the base point `0` vanishes to second order.

No side condition: at `ε = 0`, `al = 1` and `J = 1`.
-/

open Set Filter Topology

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

namespace LopLin

variable {J A U0 U1 : ℝ → ℝ} {j' a' v0 v1 : ℝ} (k m p q : ℝ)
''' % H[:16])

for n in NAMES:
    tree = ast.parse(bodies[n].replace('^', '**'), mode='eval').body
    e = to_sym(tree)
    val = sum(sp.diff(e, s) * d for s, d in ((Ji, jp), (al, ap), (u0, d0), (u1, d1)))
    val = sp.simplify(val.subs({Ji: 1, al: 1, u0: 0, u1: 0}))
    val = sp.expand(val)
    out.append('''/-- `%s` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem %s_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => %s (J e) (A e) k m p q (U0 e) (U1 e)) (%s) 0 := by
  unfold %s
  refine (%s).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring
''' % (n, n, n, lean_poly(val), n, term(tree)))
    # value at 0 (for the products with u2, u3, u4)
    v0e = sp.simplify(e.subs({Ji: 1, al: 1, u0: 0, u1: 0}))
    out.append('''theorem %s_zero : %s 1 1 k m p q 0 0 = %s := by
  unfold %s; ring

''' % (n, n, '(' + lean_poly(v0e) + ')', n))

open(sys.argv[1], 'w', encoding='utf-8').write('\n'.join(out))
print('written', sys.argv[1])
