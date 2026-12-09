# W3P report: N-1 symbolic identification, ShellProfNum literals, PF1 exact node (Dec 9, 2026)

Python only. No pinned file, no Lean file and nothing outside `W3P/` was written. Records: `LOG.md`, `tools/`, `out/`,
`logs/`, `run.sh`. Pinned inputs are asserted against `FINAL_manifest_v39.json`. Every output JSON has an `args` block
(argv, versions, git HEAD of the Lean repo, sha256 of every input). Watchdog: RSS ≤ 800 MB, nice 19, no `ulimit -v`.

| Item | Verdict | Key numbers |
|---|---|---|
| **N-1** χ_k (k = 3, 4) and Dβ₂₂: certificate form = Lean form | **PASS** [sym, staged, exact; 135 checks; one hand lemma] | peak RSS 108.6 MB |
| **SPN** `ShellProfNum` | **PASS**: 9 literals, all ≥ the pinned arb upper bound | rooms 3.0e-7 to 6.6e-6 |
| **PF1** `MDataArith` at `hairK` + FWL literals (order m3 → s2 → m4) | **PASS**, every node holds in exact rationals | tightest: s2c 1.24e-6, m4c 4.07e-6, s2s 4.89e-6 |
| Double run | **byte-identical** (3 outputs) | |

## 1. N-1: χ_k (k = 3, 4) and Dβ₂₂ (`tools/n1_sym.py`, `out/n1_sym.json` 8ef47902…)

### 1.1 What was compared
- **Certificate side.** These are the actual objects of the pinned `n1_chart.py` (k ≤ 3, plus `B22`, `DBETA22`) and
  `chart4_shell.py` (k ≤ 4). Their symbolic segments are exec'd verbatim from the pinned files; nothing is copied.
- **Lean side.** These are the atomised objects parsed from the Lean text:
  - `ECE_eval_two/three/four` (Jets.lean) and the defs `ECE 0`, `ECE 1`;
  - `NJ_eval_i`, `PJ_eval_i`, `IQ`, `FXJ_eval_j`, `RJ_eval_j` (JetsSimp.lean);
  - `Dat` (Jets.lean);
  - `rr`, `cB`, `dcB`, `dEB22`, `EB2_two` (Split.lean);
  - `dbeta22V`, `Bk2`, `st2` (ChartNum.lean). The def text is asserted verbatim.
- **Map Ψ** from the Lean atoms to the certificate symbols:
  - Y ↦ s + e₀, rY ↦ cos d₀, rH ↦ sin d₀;
  - u ↦ u₀, kᵢ ↦ d_{i+1}, bᵢ ↦ bᵢ (Lean bᵢ = u⁽ⁱ⁺¹⁾ = certificate bᵢ);
  - iq ↦ 1/Ψ(Yp).

### 1.2 Structure of the proof
Notation: ∂_J is the certificate's total derivative (`n1_chart.dsig`, extended):

  ∂s = 1, ∂e₀ = −η, ∂dᵢ = d_{i+1}, ∂u₀ = b₀, ∂bᵢ = b_{i+1}, with η = 2sin²(d₀/2) + b₀ sin d₀ + u₀d₁cos d₀.

J is the certificate's own `to_syms`.

| Step | Checks (exact) | Content |
|---|---|---|
| [A] Lean side, formal | 25 | `NJ_i`, `PJ_i` are the RB-derivatives of N and Yp. `IQ_m`, `FXJ_j`, `RJ_j` are the RM-derivatives of iq, N₀iq, Y·iq. **`ECE k = (r·RM)ᵏ(N₀ iq)`, r = Y iq, k ≤ 4**, as polynomials in the mid atoms (1, 2, 6, 15, 32 monomials). |
| [B] generators of Ψ | 24 | ∂_J Ψ(m) = Ψ(RM m) for m = N₀..N₃, P₀..P₃, iq (expand/cancel) and for Y. The Y case is cos d₀ = 1 − 2sin²(d₀/2), checked exactly by the rational parametrisation t = tan(d₀/4). It is the only trig identity used anywhere (recorded: it is not trig-free). The base atoms are checked as well. |
| [C] multiplier, seed, Stirling | 14 | J((1+E)s) = Ψ(Y iq) (Weierstrass). J(b + Φ) = Ψ(N₀ iq) (cancel; no trig identity). J(Dᵏb) = Lean `Dat k`, k ≤ 4. All three hold for both code files. |
| [D] chain rule of J | 58 | J(F′) = ∂_J J(F) on every generator F of the certificate's function ring, for both files: s, dl⁽ⁿ⁾, u⁽ⁿ⁾, sin/cos dl, sin/cos(dl/2), e⁽ⁿ⁾, E⁽ⁱ⁾ over the whole symbol range. χ_k is fully resolved. **Direct stage checks on the actual pinned objects: χ_k + Dat_k = J((1+E)s)·∂_J(χ_{k−1} + Dat_{k−1}) for k = 1, 2 (both files); see §1.4 for k = 3, 4.** |
| [E] Dβ₂₂ | 7 | see §1.5 |

**Conclusion.** For k ≤ 3 (n1_chart) and k ≤ 4 (chart4_shell):

  χ_k^cert = Ψ(ECE k) − Dat_k,

as real-analytic functions on the domain where s > 0, Yp ≠ 0, 1 − η ≠ 0 and DEN ≠ 0, with (rY, rH) = (cos d₀, sin d₀).

The one step that is not machine-checked is a standard **hand lemma**: two derivations that agree on generators agree on the generated (localised) ring. It is used twice: Ψ∘RM = ∂_J∘Ψ, and J∘d/ds = ∂_J∘J.

Given that lemma, the argument runs as follows:
- (Ψ(r)∂_J)ᵏ applied to Ψ(N₀iq) equals Ψ(ECE k), by [A] and [B].
- (J((1+E)s)∂_J)ᵏ applied to J(b+Φ) equals χ_k + J(Dᵏb), by [D] and by the code reading CHI = J(Tᵏb − Dᵏb) + J(TᵏΦ).
- [C] identifies the multipliers, the seeds and the Stirling terms.

### 1.3 Coefficients
**Coefficient extraction commutes.**
- The certificate defines its coefficients as follows:
  - A = χ at b₂ = b₃ = b₄ = 0;
  - B_{k2} = ∂χ/∂b₂ at b₂ = 0;
  - B_{k3} = ∂χ/∂b₃, B_{k4} = ∂χ/∂b₄;
  - Q = ½∂²χ/∂b₂².
- Lean defines `Ak`, `Bk2`, `Bk3`, `Bk4`, `EQ` by evaluation differences at b ∈ {0, ±1}, minus `Dat`.
- Both sides are the same polynomial, of degree ≤ 2 in b₂, affine in b₃ and b₄, with no cross terms: Lean proves this in `Ek_setB`; the certificate asserts it.
- So the extractions agree. This covers the following `ChartNum` fields:
  - `chiR3`, `XR3` (χ^add_3), `b32R`, `b33R`;
  - shell `AshK 4`, `Bsh42`, `Bsh43`, `Bsh44`, `Bsh422`;
  - and again every k ≤ 2 field.

**Ledger label proposed:** "[sym, staged exact + hand lemma (derivation on generators)]", replacing "[sym at 6 points]".

### 1.4 Direct stage checks k = 3, 4 (optional; `tools/n1_extra.py`)
This is a mechanical confirmation of [D] at the actual objects, run under a 760 MB watchdog polled every 0.5 s. It is exact cancel with the trig functions as independent atoms, so it is purely formal.

| Check | Result |
|---|---|
| n1_chart k = 3: χ₃ + Dat₃ = J((1+E)s)∂_J(χ₂ + Dat₂) | **True**, peak 130 MB (`out/n1_extra_n1_k3.json` 12ccfd9d…) |
| chart4_shell k = 3 | **True**, peak 131 MB (`out/n1_extra_c4_k3.json` 0ecbba50…) |
| chart4_shell k = 4 | **not completed**: killed at 765.1 MB polled (limit 760, still under 800). The full cancel at k = 4 needs > 760 MB, amount unknown. It is not needed: [D] proves the same on generators. |

The proof of §1.2 therefore stands on generators for all k. In addition, the stage recursion is confirmed directly on the pinned objects for k ≤ 3 in both files.

### 1.5 Dβ₂₂
These four identities are all exact:
1. Lean, formally: the RB-derivative of rr²c_B (with iq = 1/Yp) equals `dEB22`, by cancel.
2. Directly: n1 `B22` = Ψ(rr²c_B) − s², by Weierstrass.
3. n1 `DBETA22` = s·∂_J(B22/s²), by expand.
4. ∂_J Ψ(rr²c_B) = Ψ(dEB22), by cancel. Here ∂_J is written with η replaced by 1 − Ψ(Yp). This is the same operator: η = 1 − Ψ(Yp) is checked exactly by Weierstrass.

Assembly from these: DBETA22 = (Ψ(dEB22) − 2s)/s − 2(Ψ(rr²c_B) − s²)/s² = Ψ(`dbeta22V`), using `Bk2 2 = EB2 2 − σ²` and `EB2_two`.

A **direct** Weierstrass cancel of DBETA22 − Ψ(dbeta22V) was attempted and killed by the watchdog. It peaked at 803.6 MB at 2 s polling, so it ran at most one polling interval above the line. It is not needed.

## 2. SPN: `ShellProfNum` (`tools/pf1_spn.py`, `out/spn_literals.json` 9392561f…)

Only the fields that the Lean-shaped replay PF1 (= `flux2_data.py` X4) uses are kept.
- `Dd_sup`, `Pbar` and `P_int_ds[0,1]` are not used, so they are not proposed.
- |S|_s is not a field. Lean bounds it by ∫ dσ/σ ≤ 3/(57+σ_tip) ≤ **4/73**, using TipEncl (no log). This is ≥ the certified log(57.76/54.75) = 0.0535191; it enters only through A_k ≈ 1e-44.

```lean
/-- **Fixed-number premise: the profile part of F:lem:data on the shell** (W3P SPN; REVIEW_W2A §4.4).
`d = d_c(α, ·)` at `c = −σ_tip`, `P⁽ⁱ⁾ = Pj D α i` (x-derivatives of `αψ̂₃′ + α²ĥ₂′`), `ds = dσ/σ`, `σ = x + σ_tip`, at every
`|α| ≤ 2.5·10⁻⁴`. Certificate: `chart4_shell.json` (pinned v39), integrals over the whole shell `σ ∈ [54.75, 57.76]`. Only the fields
the Lean-shaped replay PF1 uses. `P⁽⁴⁾` and `D⁴d` need `ψ̂₃⁽⁵⁾`, `ĥ₂⁽⁵⁾` (far-field piece, `SlowData5`). -/
structure ShellProfNum (S : Shrinker) (D : SlowData5) : Prop where
  dDint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ k : Fin 5,
    ∫ σ in (57 + S.sigmaTip)..(60 + S.sigmaTip),
      sDer k (SA.D1.TR.dProfC D.toSlowData α (-S.sigmaTip)) (Real.log σ) ^ 2 / σ ≤ dShI k
  Pint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ i : Fin 3,
    ∫ x in (57 : ℝ)..60, Pj D.toSlowData α ((i : ℕ) + 2) x ^ 2 / (x + S.sigmaTip) ≤ PShI i
  P2sq : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    ∫ x in (57 : ℝ)..60, Pj D.toSlowData α 2 x ^ 4 / (x + S.sigmaTip) ≤ P2sqSh
```

The proposal uses the existing `Pj` (ChartNum.lean) on `D.toSlowData`; no new `Pj5` def is needed. On x ∈ [57, 60], which lies inside the far-field piece, `iteratedDeriv 5` is the true derivative.

**Fidelity notes:**
- **d.** Certificate `dD[k]` = α(Dᵏψ̂₃′ − 1.3056·pᵏσᵖ) + α²Dᵏĥ₂′ at x = σ − σ_tip. Lean `dProfC` has cU = 816/625 and pExp = 5123/5000, which match.
- **P⁽ⁱ⁾.** Certificate `Pj[i] = α|ψ̂₃⁽ⁱ⁺¹⁾| + α²|ĥ₂⁽ⁱ⁺¹⁾|` matches Lean `Pj D α i`.
- **Range and |α|.** The cells cover σ ∈ [54.75, 57.76] ⊇ [57+σ_tip, 60+σ_tip], and the integrands are ≥ 0. |α| ≤ 2.5e-4 is covered by the bounds AL·|·| and AL²·|·|.

Each literal is the smallest 6-significant-digit decimal ≥ the pinned upper double. The upper double is ≥ the arb upper endpoint; both comparisons are checked exactly.

```lean
def dShI : Fin 5 → ℝ := ![8.31165e-10, 2.84762e-9, 1.0725e-8, 4.26808e-8, 1.7588e-7]
def PShI : Fin 3 → ℝ := ![2.82572e-15, 4.40497e-19, 5.3376e-22]   -- i = 2, 3, 4
def P2sqSh : ℝ := 1.49258e-28
```

| Literal | Value | Pinned up double | Room over arb upper | `@cert` key |
|---|---|---|---|---|
| dShI 0..4 | 8.31165e-10, 2.84762e-9, 1.0725e-8, 4.26808e-8, 1.7588e-7 | 8.31164748e-10, 2.84761466e-9, 1.07249502e-8, 4.26807106e-8, 1.75879127e-7 | 3.0e-7, 1.9e-6, 4.7e-6, 2.1e-6, 5.0e-6 | `res.Dd_int_ds.k` |
| PShI (i=2,3,4) | 2.82572e-15, 4.40497e-19, 5.3376e-22 | 2.82571398e-15, 4.40496352e-19, 5.33759295e-22 | 2.1e-6, 1.5e-6, 1.3e-6 | `res.P_int_ds.i` |
| P2sqSh | 1.49258e-28 | 1.49257019e-28 | 6.6e-6 | `res.P2sq_int_ds` |

The tags all have the form
`@cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json key=<key> raw=<up double> lit=<lit> dir=up kind=c`.
The exact text is in `out/spn_literals.json` (`cert_tags`). The file is pinned in v39 (88307694…).

There is a vector-tag version with the literal defs, ready to paste: `out/ShellProfNum_literals_proposal.lean.txt`. It uses the forms `key=res.Dd_int_ds.{0,1,2,3,4}`, `res.P_int_ds.{2,3,4}` and `res.P2sq_int_ds`. `numerics_table.py --strict` on it gives **3 OK, 0 FAIL, all pinned** (`logs/numerics_table_spn.log`).

## 3. PF1: `MDataArith`, exact rationals (`tools/pf1_spn.py`, `out/pf1_exact.json` 028e0a04…)

**Inputs (Lean literals).**

| Source | Values |
|---|---|
| `hairK` | Eh = (1.2004e-6, 1.0442e-4, 0.0567904); C0 1 = 1.6626e-4, C1 1 = 5.52694e-8; C0 2 = 116.3593, C1 2 = 0.2605999 |
| ChartNum shell | `AshK`, `Bsh22..44`, `Bsh422`, `rhoSh`, `eSh` |
| SPN | the literals of §2, and Sds = 4/73 |
| θ | exact, from `flux2_data.json` (pinned) |
| constants | σ_min = 54.75, σ_max = 57.76, y_max = 57.76 + eSh, β_A = 2 |
| targets | `FWL.M0..m4s`; for the level-4 s₂ term, `FC.sig2c`, `FC.sig2s` of `flux2Consts_hairR` |

Square roots enter only through witnesses: r ≥ 0 with r² ≥ x, where r is the smallest 12-digit decimal ≥ √x. The witnesses are zq_k, rD_k, rS, rP_i, rP2sq, and isq (r²·54.75 ≥ 1). Every node is then a rational inequality.

**Definitions used by the nodes.**
- y₀ = zq₀ + rD₀ + A₀rS; y₁ = zq₁ + rD₁ + A₁rS.
- r₂ = zq₂ + rD₂ + A₂rS + B₂₂rP₂; y₂ = r₂ + B₂₂·isq·M̄₂ (with the literal M̄₂).
- c₃ = rD₃ + A₃rS + B₃₂(M̄₂isq + rP₂) + B₃₃rP₃.
- c₄ = rD₄ + A₄rS + B₄₂(M̄₂isq + rP₂) + B₄₃rP₃ + B₄₄rP₄ + 2B₄₂₂rP2sq.
- Windows are written as lists of (w², a, b), and a node is Σw²a/θ ≤ m_c and Σw²b/θ ≤ m_s.
- F = y_max⁵/28·2.
- s₃² = 1/(σ_min⁵(1 − B₃₃/σ_min³)²) and s₄² = 1/(σ_min⁷(1 − B₄₄/σ_min⁴)²).

**Window lists.**
- **Level 3:** L₃ = s₃²·[(1+ρ, F·C0₁, F·C1₁), (1, 0, c₃²), (9, 0, y₂²), (4, 0, y₁²)].
- **Level 4:** L₄full = s₄²·[ L₄ ++ 36·Y₃ ++ (121, 0, y₂²) ++ (36, 0, y₁²) ], where
  - L₄ = [(1+ρ, F·C0₂, F·C1₂), (1, 0, c₄²)] ++ (B₄₃²/σ_min)·L₃ ++ [(4B₄₂₂²M̄₂²/σ_min, **FC.sig2c**, **FC.sig2s**)];
  - Y₃ = [(1+ρ, F·C0₁, F·C1₁), (1, 0, c₃²)] ++ (B₃₃²/σ_min)·L₃.

The term order matches θ (4 and 15 entries).

| Node (exact) | Room | Meaning |
|---|---|---|
| M0: σ_max·y₀² ≤ M̄₀² | 4.566e-3 | M₀ ≤ σ_max^½ y₀ |
| M1: y₁² ≤ σ_min·M̄₁² | 4.918e-4 | M₁ ≤ σ_min^−½ y₁ |
| M2: (r₂ + y₁)² ≤ σ_min³(1 − B₂₂/σ_min²)²·M̄₂² | 1.303e-2 | level-2 absorption |
| m3c: Σw²a/θ ≤ FWL.m3c | 5.419e-4 | ∫_I M₃² ≤ m3c + m3s T |
| m3s | 3.359e-2 | |
| s2c (DataArith): M̄₂·m3c ≤ FC.sig2c | **1.244e-6** | Agmon window (already Lean, `dataArith_hairR`) |
| s2s (DataArith): M̄₂²/3 + M̄₂ + M̄₂·m3s ≤ FC.sig2s | 4.887e-6 | |
| m4c: Σw²a/θ ≤ FWL.m4c (with FC.sig2c/s) | **4.070e-6** | ∫_I M₄² ≤ m4c + m4s T |
| m4s | 1.252e-3 | |

Rooms are literal/needed − 1; for the squared nodes they are given for the unsquared literal.

**Cross-check.** The exact node values agree with the GATES arb replay at hairK (`flux_gate_hairK.json`) to ≤ 1.3e-12 relative: m3c 1.5788184e-5, m3s 2.7185950e-7, m4c 3.6758690e-3, m4s 8.4515428e-6. The small differences are Sds = 4/73, y₂ formed with the literal M̄₂, and the witnesses.

**Lean shape proposal.**
- A witness structure `MDataWit` with fields `zq : Fin 3 → ℝ`, `rD : Fin 5 → ℝ`, `rS`, `rP : Fin 3 → ℝ`, `rP2sq`, `isq`.
- `MDataWit.ok K r`: nonnegativity plus the r² ≥ x conditions above.
- `MDataArith K r`: the nine node inequalities, with the definitions y₀, y₁, r₂, y₂, c₃, c₄ and the lists as `def`s.
- Instantiate at `hairK` with the 12-digit witness literals of `out/pf1_exact.json` (`witnesses`). All of it is closable by `norm_num`.
- `fluxMData_of_shell` then takes `(hA : MDataArith hairK r) (hr : r.ok hairK)`.
- F4 order: prove `m3win` first, then `win_s2` (Window.lean, `DataArith`), then `m4win`. The s₂ list entry uses the window literals `FC.sig2c`, `FC.sig2s`, not the m3 values.

## 4. Records
- **Final double run** (`run.sh`; one process at a time):
  - `n1_sym.json` 8ef47902ceeab787…, peak 108.6 MB;
  - `spn_literals.json` 9392561f169c4e00…, peak 66.4 MB;
  - `pf1_exact.json` 028e0a04236ab11e…;
  - all **IDENTICAL** between run 1 and run 2 (`logs/run_all.log`).
- **Pinned inputs**, asserted against v39: `n1_chart.py` c29f4d77…, `chart4_shell.py` 97e66ce9…, `chart4_shell.json` 88307694…, `flux2_data.json` f54a7774….
- **Not pinned** (hashed in `args`): the Lean files (repo HEAD 2e66bc2, with the TipRay files untracked).
- **Owed by a future pin stage:** the three W3P outputs, together with the GATES `flux_gate*.json` that the FWL tags cite.
