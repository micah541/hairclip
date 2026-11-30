# AUDIT_chi32: the χ₃₂ boundaries (WP8 finding A1)

Nov 24, 2026. Read-only audit. The only files written are in this directory: `cert_chi32.py` and `cert_chi32.json`
(arb, 128 bits, outward rounding, sha256 58ab6e47…).

## Verdict: WORDING ONLY

The finding is **confirmed** for the texts and **refuted** as a gap in the certified code. Every certified consumer
either defines χ in σ with the interval σ_tip, or uses an x-range that contains the true χ-region. The false
statements are in prose only: "χ = 1 for x ≤ 31.25" and "strip [31.25, 34.25]". No margin is consumed.

## 1. Definition and certified endpoints

- **Texts.** χ = χ₃₂(σ) = S₇((32 − σ)/3), with σ = x + σ_tip.
  - `step3_proof_v32.tex:59` (closed);
  - `ei_lemma_v4c_v44.tex:36` ("χ = 1 for σ ≤ 29");
  - `E0_LEMMA_v4c_v44.tex:88, 92` (strip σ ∈ [29, 32]);
  - `step3nl_v4c/BOOTSTRAP.md:4`.
- **Code.** The definition is the same everywhere: `smooth((32 − sig)/3)` with `sig = x + sig_tip`.
  - step 3: `agent_coup/coup_common.py:61`, `v4bcert/strip_cubic_v4c.py:54`, `e0_strip_drift.py:98`, `agent_mod/ibp/ibp_boxes.py:44–47`;
  - step 4: `step4/p2/t9h/h1.py:160`.
- **Certified endpoints** [cert, `cert_chi32.json`]. They use σ_tip ∈ [−2.2490776515195, −2.2490776505754].
  - χ = 1 exactly for x ≤ x₀ = 29 − σ_tip ∈ [31.2490776506, 31.2490776516].
  - χ = 0 for x ≥ x₁ = 32 − σ_tip ∈ [34.2490776506, 34.2490776516].
  - So **31.24908 / 34.24908 is confirmed.**
  - The sliver (x₀, 31.25] has width ≤ 9.2235e-4.
  - On the sliver: 1 − χ ≤ 3.128e-13, |χ′| ≤ 1.357e-9 and |χ″| ≤ 4.412e-6, all [cert]. The finding's estimate of 3e-13 holds.
  - 34.25 − x₁ ≥ 9.22e-4 > 0, so "χ = 0 for x ≥ 34.25" and "supp w̃ ⊂ |x| ≤ 34.25" are true.

## 2. Consumers of 31.25 / 34.25 (and the related 16.25 regions)

### (a) Code that integrates in σ: exact, no issue

**Step-3 verifier v4c and its certified inputs.**
- Core cells σ ∈ [8, 29], with χ = 1 used only there:
  - `cubic_E0fine.py:88` (D-2a core cubic). The `BRK … 31.25` region names are only labels for the σ cells.
  - `alin_E0.py:74`, `alin_E0_spec.py:82`.
- Strip cells σ ∈ [29, 32], with χ, χ′, … enclosed:
  - `strip_cubic_v4c.py:60` (H8);
  - `e0_strip_drift.py:141`;
  - `agent_coup/run_coup.py` STRIP = (29, 32) (sB, IA, sA, d0–d3 = DS0–DS3);
  - `r2_strip_ibp.py`, `dmod_norms.py`, `psi3ip.py`, `q2_ip.py`, `agent_mod/bloop/*`, `ibp_boxes.py`.
- σ ∈ [8, 32] whole: `nlin_E2.py:78`, `n3_forcing.py:84`, `garding_cert.py:59`, `e2_nlin_regions.py:93`.
- The core and strip cover σ ≤ 29 and σ ∈ [29, 32] exactly. The texts' x-ranges are never used to split them.

**Step 4.**
- `h1.py:159–160` takes χ in σ. The guard `x < 34.25` is safe because x₁ < 34.25.
- `ibp_boxes` (used by `clam.py`) takes χ in σ.
- `t7/certdata.py:21` uses X1 = 29 − STIP and XE = 32 − STIP.

### (b) Code that uses x-ranges containing the true region: no issue

- **Box sups on [16.25, 34.25] or [0, 34.25].** These are the strip boxes U3_strip_S0..S2, B-d, E0_w_all34 and CF_* in `closure.py:84–99`, together with `rhs_iv.py:138–141`, Φ(34.25), KW = K_W[30, 34.25] and `e0_strip_drift` KW = 1/W(34.25).
  - They contain the true strip [x₀, x₁] and the true core.
  - W is decreasing (ψ′ > 0), so W ≥ W(34.25) holds on the strip.
- **Commutator constants** (`agent_sob/sob_constants_P2.py:316–330`). These already use the certified enclosure [31.249, 34.250], ρ_max = ρ(31.249) and length 3.001.
- **SRW** (`e2_consts.py:107–112`). It evaluates (ρ/W)^{1/2} at x = 31.24 < x₀, and that quantity is decreasing.
- **wstrip = √(6 W3125)(…)** (`rhs_iv.py:294`, W3125 = (1 + 31.25²)⁻²). This is the only place where a 31.25-value is used as a bound on the strip.
  - [cert] ψ(31.249) − 2 log(1 + 31.25²) ≥ 1.205e-3 − 1.279e-4 > 0. So W(x) ≤ W3125 for every x ≥ 31.249, which includes the whole true strip.
  - This is exact, and no margin is used.
  - Even the crude bound (1 + x²)⁻² leaves the factor-2 slack of E2_AUDIT E2-10 at ≥ 1.9997 [cert].
- **Step 4, Lemma 4b on [0, XE]** (`t7/nlterms7.py`, `clam.py`). XE and X1 are σ-defined, as in (a).
- **x-boxes in GS and the (A) chain.** These are `fix14_interface/GS_boot.py`, `GS_tau1.py`, `C1_ke.py` (step4 v38 copies), `lemmaS_GN.py` [34.25, 60] and `t8se/*` (tip box on x ≤ 34.25).
  - They are boxes on x-regions, asserted on the same x-regions. They make no claim about χ.
- **Flux** (`fix8`, `fix13/flux`). It uses only OR = [57, 60]. χ₃₂ does not enter.

### (c) Statements that assume the rounded boundary (text only)

| file:line | statement | status / effect |
|---|---|---|
| `fix27_texts_v44/C1_identification_v44.tex:148` | "On x ≤ 31.25, i.e. y ≤ 29, where χ = 1: ∫₀^{31.25} e″² ≤ ρ(31.25)⁻¹ ‖(χe)″‖²_ρ" | false on the sliver. The lemma is qualitative (finiteness), and with 31.249 the two ranges still cover [0, ℓ̃]. **Wording** |
| `ei_lemma_v4c_v44.tex:57` (H8) | "\|w\|,\|w′\|,\|w″\| ≤ 0.02 on the strip [31.25, 34.25]" | misses (x₀, 31.25] for \|w″\|. The code asserts the box on [16.25, 34.25] (`closure.py:89–91`), which covers it. **Wording** |
| `bootstrap_v44.tex:37` | "\|w\|,\|w′\| ≤ 0.01 … on [16.25, 31.25]" (D-2a box); strip box "on σ ∈ [29, 32]" | **correct as stated.** The D-2a box is needed on [16.25, x₀] ⊂ [16.25, 31.25], and the strip box is exact. An optional clarifier is below |
| `step3_v44_main.tex:106`; `erratum_v44.tex:588` | "monotonicity of W on [31.25, 34.25]" | the true strip is [x₀, x₁] ⊂ [31.249, 34.25]. ψ′ > 0 for all x > 0, so the claim holds there too. **Wording** |
| `erratum_v44.tex:380` (E0-8) | "alin covers x ≤ 31.25 only" | the code covers σ ≤ 29, i.e. x ≤ x₀. **Wording** |
| `step3_proof_v32.tex:59, 78, 80` (closed v3.2) | x = 31.25 / 34.25 for σ = 29 / 32; y ∈ [14, 28] ↔ x ∈ [16.25, 30.25] | closed; do not edit. Record it in the erratum |
| code comments and JSON labels: `strip_cubic_v4c.py:4, 100` (`strip_x=[31.25, 34.25]`), `constants.py:17, 38, 148` (KREG/region label "16.25<x<=31.25"), `cubic_E0fine.py:6, 70`, `alin_E0*.py:6` | labels only; the computations are in σ | the files are pinned, so leave them. Record in RECORDS_ERRATA |

## 3. Text fixes for the next round (v45, new files)

1. `C1_identification_v44.tex:148`:
   - "On $x\le31.25$, i.e. $y\le29$" → "On $x\le31.249$ ($<29-\sigma_{\rm tip}$, so $y<29$)";
   - "$\int_0^{31.25}$" → "$\int_0^{31.249}$";
   - "$\rho(31.25)^{-1}$" → "$\rho(31.249)^{-1}$" (twice).
   - The range "$x\ge30.25$" stays as it is, and the conclusion is unchanged.
2. `ei_lemma_v4c_v44.tex:57`: "on the strip $[31.25,34.25]$" → "on the strip $\sigma\in[29,32]$ ($x\in[29-\sigma_{\rm tip},32-\sigma_{\rm tip}]\subset[31.249,34.25]$; asserted on $[16.25,34.25]$)".
3. `step3_v44_main.tex:106` and `erratum_v44.tex:588`: "$[31.25,34.25]$" → "$[31.249,34.25]$ (W is decreasing for all $x>0$)".
4. `erratum_v44.tex:380`: "alin covers $x\le31.25$ only" → "alin covers $\sigma\le29$ ($x\le29-\sigma_{\rm tip}<31.2491$) only".
5. Optional, at `bootstrap_v44.tex:37` after "on $[16.25,31.25]$": "(this contains the core part $\sigma\le29$, $x\le29-\sigma_{\rm tip}$, beyond $16.25$)".
6. New erratum line: "χ₃₂ is defined in σ. Its x-transition points are $29-\sigma_{\rm tip},32-\sigma_{\rm tip}\in[31.24907765,31.24907766]$, $[34.24907765,34.24907766]$, not 31.25, 34.25 (v3.2 :59, :78). χ = 0 for x ≥ 34.25 is true. χ = 1 holds for x ≤ 31.249, not for x ≤ 31.25 (on the sliver, 1 − χ ≤ 3.13e-13 [cert]). Every certified computation integrates in σ or over x-ranges containing [x₀, x₁] (AUDIT_CHI32.md). The pinned code labels 'x in [31.25, 34.25]' are names only."
7. RECORDS_ERRATA: list the code labels of §2(c), last row.

## 4. Side observation (outside the finding; step 4 closed)

Step 4's T7 (`t7/certdata.py:21`, `t7/r3core.py:13`, `t6/weights.py:13`) uses the point value STIP = −2.249077651121112. Step 3 uses the interval.

- STIP lies inside the certified enclosure.
- Any step-3 / step-4 mismatch in χ is confined to |Δx| ≤ 5e-10. There 1 − χ ≤ 35(1.7e-10)⁴ < 1e-37 [hand, from the same 35t⁴ bound].
- This is negligible and needs no action. If wanted, add one sentence to the step-4 text: "the T7 tables use the midpoint of σ_tip".
