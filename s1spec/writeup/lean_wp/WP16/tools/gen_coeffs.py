"""Print Lean expressions for the coefficients of graph_struct.pkl (curvature part of the graph operator,
F = -(J/al) kss as a polynomial in u2,u3,u4).  Variables Ji al k m p q u0 u1."""
import pickle, sympy as sp, sys
d = pickle.load(open('/home/claude/s1spec/step3nl_v4c/graph_struct.pkl', 'rb'))
names = {(0,0,0): 'c000', (0,0,1): 'c001', (0,1,0): 'c010', (1,0,0): 'c100', (1,1,0): 'c110', (2,0,0): 'c200', (3,0,0): 'c300'}
for mon, cf in sorted(d.items()):
    s = sp.sstr(cf).replace('**', ' ^ ')
    print(f"/-- coefficient of u2^{mon[0]} u3^{mon[1]} u4^{mon[2]} (graph_struct.pkl key {mon}) -/")
    print(f"def {names[mon]} (Ji al k m p q u0 u1 : ℝ) : ℝ :=\n  {s}\n")
