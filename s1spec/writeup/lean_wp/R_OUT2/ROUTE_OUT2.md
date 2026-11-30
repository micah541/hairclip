# ROUTE_OUT2: the dropped eps-derivative factor in the outer level-2 IBP routes (Lemma S(A), R5')

28 Nov 2026, Fable. Read-only on chain, export, Lean, texts; no Lean compiled; written only in `lean_wp/R_OUT2/`.
Labels: [cert] arb prec 200 outward, this unit's `tools/out2_cert.py` (uses the chain's own cell/Taylor machinery and A-tables);
[sym] sympy exact; [read] read in the cited file; [est] estimate. Nothing here says (D1), Lemma S(A) or step 3 is closed.

## Verdict: the omission is real; a route INSIDE the current SAlit exists. No SAlit change, no chain rerun, no re-pin.

## 1. Confirmation

- [read] `outer_L2.py:100` `c0 = A(v*mult*co)`; `ramp_rep.py:132` `c0 = A(v*mult*4**p*co)`. Both use the same tables, the same
  `leib(d)` (p = derivatives on eps = e^{-4s}, q on omega*rem, u on A) and D[m,q] = (d/ds − 1)^q rem_m (omega only). The outer
  script does carry the factor in T5/T6/T7 and the interpolation remainder (KAP = 5; `+4 D[m,q]` at l.167), not in `level_classes`.
  Only level 2 is hit (levels 0, 1 have d = 0 on O). No other `leib` user in `rigor/`.
- [sym] `tools/leib_check.py`: d^d/ds^d[eps·om·rem·A] = eps·om·Σ d!/(p!q!u!)(−4)^p D_q A^(u), residual 0 for d = 1, 2; without (−4)^p it is not an identity.
- [cert] regression: mode `asis` reproduces the pinned `out/outer_L2.json` level-2 kappa to all printed digits
  (6.23115864852e-9, 3.91448135104e-8, 1.24150809396e-5).
- [cert] mode `patched` (4**p restored as a triangle bound, chain's parameter rule): kappa_2 ≤ 6.72218177e-9 / 4.22374587e-8 /
  1.24463534e-5 = ×1.078801 / ×1.079005 / ×1.002519 of pinned (same ratios vs SAlit, pad 1e-9). D3's numbers are confirmed.
  Affected class sups: (0,2) 1.7624e-9 → 1.9013e-9; (1,2) 1.5658e-8 → 1.6895e-8; (2,2) 1.1660e-7 → 1.4554e-7;
  (2,3) envelope K 22726.4 → 22730.3; (2,2,2) K 113646.8 → 113666.5. (2,4), (2,2,3) unchanged.

## 2. Route inside SAlit (recommended)

Two facts:
1. kappa_20 and kappa_21 come ONLY from the T2 mixed pairs (0,2), (1,2): kappa_2x = s_x·mu_x/2, with the other half s_x/(2mu_x) in
   kappa_22. mu is a free AM–GM parameter (text: "fixed mu, chosen at N2_ref"). Lowering mu by 7.9% restores both; cost in kappa_22: +2.8e-10.
2. kappa_22 is 82% the (2,3)/(2,2,2) chain, and the chain script evaluates T5 as sup[θ²/(4δ'a_oΘ)] + sup[|θ''|/2] (`outer_L2.py:210`),
   while Lemma "tools on O" (T5) and the script's own docstring (l.16) state sup[θ²/(4δ'a_oΘ) + |θ''|/2]. The two sups sit at
   opposite ends of O. Evaluating the stated form cell by cell gains 2.3% on the chain. Reserve shares / chain mu re-chosen
   (also free; old grid 10^(k/10) and 0.999 factors).

Result [cert], `out/out2_rec.log`, parameters mu02 = 131/20, mu12 = 463/100, δ_(2,4) = 423/10000, chain mu = 131/1000, δ_T5 = 9.3e-6,
reserve used 0.249523 ≤ 1/4 (asserted), N = 1200 cells:

| | new bound [cert] | pinned chain value | ratio | ≤ SAlit |
|---|---|---|---|---|
| kappa_20 | 6.22682342e-9 | 6.23115864852e-9 | 0.999304 | yes |
| kappa_21 | 3.91118868e-8 | 3.91448135104e-8 | 0.999159 | yes |
| kappa_22 | 1.22137611e-5 | 1.24150809396e-5 | 0.983784 | yes |

N = 2400: ratios 0.997857 / 0.997708 / 0.982196 [cert]. Optimised parameters (`reopt2`): kappa_22 ratio 0.983143 [cert].
Without the T5 sup-of-sum (`reopt`: only mu's and shares re-chosen) kappa_22 is ×1.00143 — NOT enough [cert]; fact 2 is needed.
Not used (further slack, untested): signed combination (d/ds − 5)^k rem instead of |D_{q+1}| + 4|D_q|; finer cells; other θ_*.

So the pinned kappa_2k (hence SAlit kap20/21/22, every (A) output, C0_2/C1_2, Lemma U, zone III, flux, step 4) remain valid upper
bounds; they are just certified by a different computation. Point term at ln 350: unaffected (D3 sympy, sign ≤ 0).

What must be done:
- **Chain records:** `outer_L2.py` is pinned (manifest_v38) and its level-2 class weights are wrong. Add an addendum certificate
  stage (new dir, like `step3nl_v4c_sliver/`): `out2_cert.py rec` promoted with args block + double run, asserting new ≤ pinned;
  pin it at the next manifest. Erratum line. Do NOT edit/rerun `outer_L2.py` now (a fixed rerun would move kappa_22 by −1.6% and force the downstream rerun for no gain).
- **Text** (`lemmaS_A` Step 5): state the 4^p factor, the mu values, T5 as sup of the sum (already the stated form), reserve 0.2495;
  class-table entries (2,2) 1.5e-7, chain share. No constant of the theorem changes.
- **Lean (level 2 only, uncommitted files):** re-export the outer level-2 block of `step3nl_v4c_d1export_L2b` (comps
  `c_F4_outer_2_*` with 4**p; the T5 field as ONE sup of the combined function at δ_T5 = 9.3e-6; parameters as exact rationals),
  regenerate `NumD1L2*` outer fields, then fork D3 resumes (`CutOutSpec2` shape unchanged). `SA/Consts.lean`, levels 0/1,
  all committed files: untouched. The Lean-mode export has its own cells: pre-check there; rooms are 7e-4 / 8e-4 / 1.6e-2
  (k0, k1 room can be widened freely: −1% in mu02, mu12 costs +2e-11 in kappa_22).
- Cost [est]: addendum stage + export + regeneration 2–4 agent-h (Opus), compute < 1 min, < 300 MB; text/erratum in the next text round.

Limits: my certificate shares the chain's tables (`tables_exact.pkl`, abs coefficients), `at_eval`, `Cells`/`tenc`; it is independent
only in the class enumeration, the 4**p factor and the parameter/T5 evaluation. The other outer tools (T3, T6, T7, envelope
divisibility) were read, not re-derived. `weights_t2.py` outer-foot terms not audited here.

## 3. Fallback (not recommended): fix `outer_L2.py` as coded and accept new constants

- SAlit: kap20 ×1.0788, kap21 ×1.0790, kap22 ×1.0025 [cert]; then o_2 +0.25%; outer is 3.56% of Ê_2 [read, asm_design_N2ref4 parts]
  → Ê_2, C0_2, C1_2 up ≈ 9e-5 rel [est]; every SAlit level-2 output and the 1e-9-padded leaves move.
- Consumers: `assembly_rep.py` (o_j/γ'), export (C0_2, C1_2, r_2), `assemble_U` (EA_of_N2, kappa_o matrix), flux lemma (level-2
  export), zone III, c_dU unaffected. Thinnest margins ×1.184 (ramp M1), ×1.239 (zone III), flux ×4.8: all hold [est].
- Reruns: t2_A → t4 → zone3 → flux reassembly (v38 chain), step-4 stages 8, 9, 18, 19, 20 + new driver/manifest, both kits + runs
  (~6.5 h each platform), both d1 exports, Lean `SA/Consts.lean` literals (committed) and regeneration/recompile of the level-0/1
  proofs that use SAlit level-2-independent fields only by name (recompile, likely no proof change), texts v45. ~25–40 agent-h + kit runs [est].

## 4. For Micah

The outer-annulus script for level 2 forgot a factor when it integrates by parts (the derivative of the weight y^-4). Fixed
naively, three constants of Lemma S(A) would rise (two by 8%, one by 0.25%) and the whole (A) chain, step-4 re-pin and kits would
have to be rerun. That is not necessary: the same script was also wasteful in two free choices, and with those chosen properly
the corrected computation gives values BELOW the three pinned constants (certified: 0.9993, 0.9992, 0.984 of them). So every
number downstream stays valid as it is. Decision: (1) recommended — keep all constants; add a small addendum certificate stage
and an erratum line, re-export the level-2 outer fields for Lean and let the level-2 Lean work resume (2–4 agent-hours); or
(2) fix and rerun the chain, re-pin, kits (25–40 agent-hours plus kit runs) for no mathematical gain. I recommend (1).

Files: `tools/out2_cert.py` (modes asis/patched/reopt/reopt2/rec), `tools/leib_check.py`, `out/out2_*.log`, `out/out2_*_N*.json`, `out/SHA256SUMS.txt`.
