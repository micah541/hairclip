"""WP23b_S: generate SAD1/DivAlg2.lean (LEVEL 2 only) from the U0 outputs; copy of WP23a_L/tools/gen_divalg_lean.py with the level filter j = 2.

Inputs: WP23a_U0/out/divAlg_L01.lean.txt (the six `divAlg_j_i ... := by ring` statements, U0 FC-1),
        WP23a_U0/out/divform_L01.json (Phi_j, signed tables).
Output: CWFlow/Hairclip/SAD1/DivAlg.lean (+ tools output gen_divalg.json with args/sha256).

Per (j, i):
  * the verbatim U0 statement `divAlg_j_i` (scalar jets), proof `ring`;
  * indexed forms `T_j_i`, `CZ_j_i`, `DPhi_j_i`, `Phi_j_i` (e : R) (X a z : N -> R), with `idAlg_j_i : T = CZ + DPhi`;
  * `hasDerivAt_Phi_j_i`: the flux derivative, from the jet rules De = -4e, D X_m = X_{m+1}, D a_r = a_{r+1},
    D z_k = z_{k+1}, as a term built from HasDerivAt.mul / const_mul / add, closed by `ring`.
Checks (sympy, exact): Phi_j = sum_i Phi_j_i; D(Phi_j_i) (chain rule) == second parenthesis of divAlg_j_i;
T == CZ + DPhi; and lhs == -2 X0 z_j D^j (e (D^2 - 5D + 6) a_{i} z_i) (definition of T_{j,i}).
"""
import hashlib, json, os, re, sys
import sympy as sp

U0 = "/home/claude/s1spec/writeup/lean_wp/WP23a_U0/out"
TXT = os.path.join(U0, "divAlg_L012.lean.txt")
JS = os.path.join(U0, "divform_L012.json")
OUT = "/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/DivAlg2.lean"
REC = "/home/claude/s1spec/writeup/lean_wp/WP23b_S/logs/gen_divalg2.json"


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


txt = open(TXT).read()
js = json.load(open(JS))
blocks = re.findall(r"theorem (divAlg_(\d)_(\d)) \((.*?) : ℝ\) :\n    (.*?)\n      = \((.*?)\) \+ \((.*?)\) := by\n  ring", txt)
assert len(blocks) == 9, len(blocks)
blocks = [b for b in blocks if b[1] == "2"]; assert len(blocks) == 3

e = sp.Symbol("e")
X = [sp.Symbol(f"X{m}") for m in range(5)]
Z = [sp.Symbol(f"z{k}") for k in range(8)]


def A(i):
    return [sp.Symbol(f"a{i}_{r}") for r in range(6)]


def parse(s):
    return sp.sympify(s.replace("^", "**"))


def D(expr, i):
    """total derivative with the jet rules."""
    out = sp.diff(expr, e) * (-4 * e)
    for m in range(4):
        out += sp.diff(expr, X[m]) * X[m + 1]
    for r in range(5):
        out += sp.diff(expr, A(i)[r]) * A(i)[r + 1]
    for k in range(7):
        out += sp.diff(expr, Z[k]) * Z[k + 1]
    return sp.expand(out)


def lean_idx(expr, i):
    """sympy polynomial -> Lean expression in indexed jets (e, X m, a r, z k)."""
    expr = sp.expand(expr)
    s = sp.sstr(expr, order="lex").replace("**", "^")
    s = re.sub(r"\bX(\d)\b", r"(X \1)", s)
    s = re.sub(rf"\ba{i}_(\d)\b", r"(a \1)", s)
    s = re.sub(r"\bz(\d)\b", r"(z \1)", s)
    return s


def monomials(expr):
    expr = sp.expand(expr)
    out = []
    for t in sp.Add.make_args(expr):
        c, rest = t.as_coeff_Mul()
        facs = []
        for f in sp.Mul.make_args(rest):
            b, n = f.as_base_exp()
            facs += [b] * int(n)
        out.append((int(c), facs))
    return out


def hyp(v, i):
    n = str(v)
    if n == "e":
        return "he"
    m = re.fullmatch(r"X(\d)", n)
    if m:
        k = int(m.group(1)); return f"(show HasDerivAt (X {k}) (X {k + 1} s) s from hX {k} (by norm_num))"
    m = re.fullmatch(rf"a{i}_(\d)", n)
    if m:
        k = int(m.group(1)); return f"(show HasDerivAt (a {k}) (a {k + 1} s) s from ha {k} (by norm_num))"
    m = re.fullmatch(r"z(\d)", n)
    if m:
        k = int(m.group(1)); return f"(show HasDerivAt (z {k}) (z {k + 1} s) s from hz {k} (by norm_num))"
    raise ValueError(n)


def fun_idx(v, i):
    n = str(v)
    if n == "e":
        return "e t"
    m = re.fullmatch(r"X(\d)", n)
    if m:
        return f"X {m.group(1)} t"
    m = re.fullmatch(rf"a{i}_(\d)", n)
    if m:
        return f"a {m.group(1)} t"
    m = re.fullmatch(r"z(\d)", n)
    if m:
        return f"z {m.group(1)} t"
    raise ValueError(n)


def deriv_term(phi, i):
    terms = []
    for c, facs in monomials(phi):
        t = hyp(facs[0], i)
        for f in facs[1:]:
            t = f"({t}.mul {hyp(f, i)})"
        terms.append(f"({t}.const_mul ({c} : ℝ))")
    acc = terms[0]
    for t in terms[1:]:
        acc = f"({acc}.add\n      {t})"
    return acc


def bound(expr, prefix):
    ks = [int(str(v)[len(prefix):].split("_")[-1]) for v in expr.free_symbols if re.fullmatch(prefix + r"\d", str(v))]
    return max(ks) if ks else 0


rec = {"args": {"argv": sys.argv, "inputs": {TXT: sha(TXT), JS: sha(JS), os.path.abspath(__file__): sha(__file__)},
                "sympy": sp.__version__}, "checks": {}}
L = []
L.append('''import CWFlow.Hairclip.SAD1.DivAlg

/-!
# WP23b_S: the divergence-form identities (Id-j) at level 2, split by `A_i`

Design `writeup/lean_wp/WP23b_DESIGN/DESIGN_L2.md` §4 (unit S; level-2 analogue of `DivAlg.lean`). **Generated** by
`writeup/lean_wp/WP23b_S/tools/gen_divalg2.py` (the generator of `DivAlg.lean` with the filter `j = 2`) from the U0 outputs
`WP23a_U0/out/divAlg_L012.lean.txt` and `divform_L012.json` (`gen_divform.py --levels 0 1 2`, residual 0). Do not edit.

Jet symbols at one point: `e = ε` (rule `De = −4e`), `X m = Ξ^{(m)}`, `a r = A_i^{(r)}`, `z k = z_k`.
For level `j` and coefficient `A_i`, `T_j_i = −2 Ξ z_j D^j(ε(D² − 5D + 6)(A_i z_i))` (the integrand of
`−2∫Ξ z_j ∂_s^j(−ε L 𝒢)`, the `A_i` share, `𝒢 = A₂z₂ + A₁z₁ + A₀z₀`, `SA:91`), and

* `divAlg_j_i` (verbatim U0 statement): `T_j_i = Σ C_ab z_a z_b + DΦ_j_i` in scalar jets, by `ring`;
* `idAlg_j_i`: the same in indexed jets;
* `hasDerivAt_Phi_j_i`: `DΦ_j_i` is the derivative of `Φ_j_i` along any jets obeying the rules (flux identity);
* `divForm_j_i`: the integrated form `∫ T_j_i = ∫ Σ C_ab z_a z_b` on `[lo, hi]`, for jets continuous on `[lo, hi]`
  that obey the rules off a finite break set, with `Ξ_m = 0` at both ends (`K6.integral_eq_of_flux`; every monomial
  of `Φ_j_i` carries exactly one factor `Ξ_m`, asserted by the generator). Instantiated with `Cut.Xi*` (which vanish
  at `ln 14`, `ln 700`) and the jets of U1/U3 in the (D1) assembly.

The `C_ab` parenthesis is the signed table `signed_tables` of `divform_L012.json`; `Ξ₃` (`X 3`) occurs only in
`C_{j,j+1}` and never in `Φ` (U0 §6). Sympy re-checks of this generator: `WP23b_S/logs/gen_divalg2.json`.
-/

open Set MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Div
''')
for (name, j, i, args, lhs, r1, r2) in blocks:
    j, i = int(j), int(i)
    T, C, DP = parse(lhs), parse(r1), parse(r2)
    phi_all = parse(js["levels"][str(j)]["Phi"])
    phi = sp.Add(*[t for t in sp.Add.make_args(sp.expand(phi_all)) if any(str(v).startswith(f"a{i}_") for v in t.free_symbols)])
    ok_id = sp.expand(T - C - DP) == 0
    ok_D = sp.expand(D(phi, i) - DP) == 0
    # definition of T: -2 X0 z_j D^j (e (D^2 - 5 D + 6)(a_i z_i))
    G = A(i)[0] * Z[i]
    P = e * (D(D(G, i), i) - 5 * D(G, i) + 6 * G)
    Pj = P
    for _ in range(j):
        Pj = D(Pj, i)
    ok_T = sp.expand(-2 * X[0] * Z[j] * Pj - T) == 0
    assert ok_id and ok_D and ok_T, (name, ok_id, ok_D, ok_T)
    rec["checks"][name] = {"T_eq_CZ_plus_DPhi": ok_id, "DPhi_is_D_of_Phi": ok_D, "T_definition": ok_T,
                           "n_T": len(sp.Add.make_args(T)), "n_CZ": len(sp.Add.make_args(C)),
                           "n_DPhi": len(sp.Add.make_args(DP)), "n_Phi": len(sp.Add.make_args(phi))}
    sig = f"(e : ℝ) (X a z : ℕ → ℝ)"
    L.append(f"\n/-! ### Level {j}, coefficient `A_{i}` -/\n")
    L.append(f"theorem {name} ({args} : ℝ) :\n    {lhs}\n      = ({r1}) + ({r2}) := by\n  ring\n")
    L.append(f"/-- `T_{j}_{i}`: the `A_{i}` share of `−2Ξz_{j}D^{j}(εL𝒢)` in indexed jets. -/\ndef T_{j}_{i} {sig} : ℝ :=\n  {lean_idx(T, i)}\n")
    L.append(f"/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/\ndef CZ_{j}_{i} {sig} : ℝ :=\n  {lean_idx(C, i)}\n")
    L.append(f"/-- The flux `Φ_{j}_{i}`. -/\ndef Phi_{j}_{i} {sig} : ℝ :=\n  {lean_idx(phi, i)}\n")
    L.append(f"/-- `DΦ_{j}_{i}`, expanded with the jet rules. -/\ndef DPhi_{j}_{i} {sig} : ℝ :=\n  {lean_idx(DP, i)}\n")
    L.append(f"theorem idAlg_{j}_{i} {sig} : T_{j}_{i} e X a z = CZ_{j}_{i} e X a z + DPhi_{j}_{i} e X a z := by\n"
             f"  unfold T_{j}_{i} CZ_{j}_{i} DPhi_{j}_{i}; ring\n")
    nX = max([int(str(v)[1:]) for v in phi.free_symbols if str(v).startswith("X")] + [0]) + 1
    na = max([int(str(v).split("_")[1]) for v in phi.free_symbols if str(v).startswith(f"a{i}_")] + [0]) + 1
    nz = max([int(str(v)[1:]) for v in phi.free_symbols if str(v).startswith("z")] + [0]) + 1
    L.append(f"""/-- The flux identity `d/ds Φ_{j}_{i}(jets(s)) = DΦ_{j}_{i}(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_{j}_{i} {{e : ℝ → ℝ}} {{X a z : ℕ → ℝ → ℝ}} {{s : ℝ}} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < {nX}, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < {na}, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < {nz}, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_{j}_{i} (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_{j}_{i} (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := {deriv_term(phi, i)}
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_{j}_{i}, Pi.mul_apply]; ring
  · simp only [Phi_{j}_{i}, Pi.add_apply, Pi.mul_apply]; ring
""")
    for c, facs in monomials(phi):
        assert sum(1 for f in facs if str(f).startswith("X")) == 1, (name, facs)
    Xs = sorted({int(str(v)[1:]) for v in phi.free_symbols if str(v).startswith("X")})
    As = sorted({int(str(v).split("_")[1]) for v in phi.free_symbols if str(v).startswith(f"a{i}_")})
    Zs = sorted({int(str(v)[1:]) for v in phi.free_symbols if str(v).startswith("z")})
    cont = "\n".join([f"    have := hcX {m} (by norm_num)" for m in Xs] + [f"    have := hca {r} (by norm_num)" for r in As]
                     + [f"    have := hcz {k} (by norm_num)" for k in Zs])
    ends_lo = ", ".join(f"hXlo {m} (by norm_num)" for m in Xs)
    ends_hi = ", ".join(f"hXhi {m} (by norm_num)" for m in Xs)
    J = "(e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)"
    L.append(f"""/-- **The integrated divergence form** `∫ T_{j}_{i} = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_{j}_{i} {{e : ℝ → ℝ}} {{X a z : ℕ → ℝ → ℝ}} {{lo hi : ℝ}} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < {nX}, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < {na}, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < {nz}, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < {nX}, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < {na}, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < {nz}, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < {nX}, X m lo = 0) (hXhi : ∀ m < {nX}, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_{j}_{i} {J}) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_{j}_{i} {J}) volume lo hi) :
    ∫ s in lo..hi, T_{j}_{i} {J} = ∫ s in lo..hi, CZ_{j}_{i} {J} := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_{j}_{i} {J}) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_{j}_{i}]
{cont}
    fun_prop
  · simp only [Phi_{j}_{i}, {ends_lo}]; ring
  · simp only [Phi_{j}_{i}, {ends_hi}]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_{j}_{i} he hX ha hz).congr_deriv ?_
    rw [idAlg_{j}_{i}]; ring
""")
L.append("""
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_2_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_2_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_2_0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_2_1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.idAlg_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idAlg_2_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divAlg_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divAlg_2_2

end CWFlow.Hairclip.Step3.SA.D1.Div
""")
open(OUT, "w").write("\n".join(L))
rec["output"] = {OUT: sha(OUT)}
json.dump(rec, open(REC, "w"), indent=1, sort_keys=True)
print(json.dumps(rec["checks"], indent=1))
