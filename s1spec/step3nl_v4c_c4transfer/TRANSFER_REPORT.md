# c4transfer: rerunning the C^3-jet producers on the C^4 slow functions (R_SDDEF F-1, route (a))

Dec 21, 2026. Stage dir `/home/claude/s1spec/step3nl_v4c_c4transfer/`. Nothing outside this directory was written, and no literal was changed.
The repo was only read, for the @cert tags in `lean/`.

## Verdict: **FAIL (stop rule)**: 73 of 210 checked Lean literals are violated by the C^4 recomputation.

Under the C^4 functions ψ̃₃, h̃₂ (`c4fun.PSI`, `c4fun.H2` = Lean `SDDef.psi3C`, `h2C`), the certified enclosures move by about 1e-11 to 5.5e-7 relative.
- Most of the consuming literals are the C^3 value plus one ulp, so they no longer cover the new value.
- The literals with real padding all still hold: psi3_f2/f3, the e0_lemma "lemma" literals (not rerun, see below), and every M_STRIP/IR/IRW/RW/XW (x ≥ 28, unchanged).
- The failures are tiny but they are failures. Route (a) as stated (assert ≤ the existing literal) does not close F-1.
- Closing it needs either new literals (re-pad from these certified values, then rerun every downstream consumer and Lean closure), or route (b), a perturbation transfer.
- Both are decisions for Micah. Nothing was changed.

## What was run
- **Shim** `c4shim.py`, applied by `run_c4.py`:
  - a post-import hook. Right after the producer itself imports `psi3fun` and `h2res`, it replaces the degree-7 C^3 Hermite corrections by c4fun's degree-9 C^4 corrections. The raw Chebyshev pieces and the far extension (x ≥ 28) are shared and untouched.
  - patched paths: `MOD.Hcorr` (u_box / jets_any / psi_iv) and `P.Hd` (`h2res.jets`). The C^3 data (`P.Hl`, `P.Hr`, `MOD.HB`) is set to None, so any unpatched path would crash.
  - self-check on every run: both patched paths give balls that overlap c4fun `piece_jets` at 7 points.
  - c4fun copy: `step3nl_v4c/agent_int/v3/c4fun.py` (2b9ded5d), the one SDDef REPORT names. R_SDDEF found the planB/c4switch copy (f483ff1c) to define the same object.
  - Precision: several modules set the global `ctx.prec` at import, so the hook keeps the original import order and precision state. The hook's own work runs at prec ≥ 200 and then restores the old value. A first attempt pre-imported the modules, which changed e0_strip_drift's precision; it is kept in `runs_attempt1_prehook/` and discarded.
- **Per stage**, under `runs/<stage>/`:
  - `c3_1`: shim inactive. It must reproduce the pinned output, and it does for every stage (see below).
  - `c4_1` and `c4_2`: the double run.
- **Run rules:**
  - `python3 -I -B` (venv interpreter), nice 19;
  - watchdog `tools/watchdog.py`: real RSS of the process tree polled every 0.25 s, kill above 800 MB; peak 165 MB; no ulimit -v;
  - background driver `tools/run_all.sh`, PID file, polled with kill -0;
  - one job at a time.
- **Records:**
  - every run writes `args.json`: argv, env, cwd, mode, the shim report, sha256 of every /home/claude module loaded, data inputs copied into the run dir, output sha256, runtime;
  - all JSON outputs are in `runs/*/*/`, and the c4 outputs are also in `out/c4/` with `SHA256SUMS`;
  - comparison: `tools/compare.py` writes `out/compare.json`; `tools/table.py` writes `out/compare.md` (full PASS/FAIL/NOT_RERUN tables, with Lean file:line).
- **Exact comparison:** the decimal literal and the JSON double are both converted to `Fraction`.
  - dir=up needs new ≤ lit; dir=down needs new ≥ lit;
  - `dir=exact` (lem_integrals `ag_min`) is treated as a lower bound, and it is unchanged anyway;
  - room = (lit − new)/|lit| for up, (new − lit)/|lit| for down;
  - every tag's `raw=` equals the reproduced C^3 value (0 mismatches), so the tag ↔ key mapping is right.
- **Run configuration:**
  - `alin_E0_spec` reproduces only with GROUP = 100 (its default is 10; probe in `runs_alin_group_probe/`);
  - cubic_E0fine uses (0.001, 0.01, 0.01) with GROUP 100 (default);
  - mod_gram2 uses `1 4 _g1s4`; bg2 uses `3 1 _g3`.

## Per producer

Room is relative; negative means violated.

| producer (output) | baseline c3 | double run c4 | runtime c4 | peak RSS | Lean tags pass/fail | tightest room |
|---|---|---|---|---|---|---|
| cubic_E0fine (cubic_E0fine_0.001_0.01_0.01.json) | identical | identical | 13 s | 120 MB | 96 / **44** | −5.5e-7 (`sup/12<x<=16.25/(0, 3, 0)`) |
| alin_E0_spec (alin_E0_spec_0.001.json → e0v4b ALIN_*) | identical | identical | 7 s | 117 MB | 2 / **2** | −2.6e-10 (ALIN_sq); ALIN_AB −2.9e-11 |
| e0_strip_drift (e0_strip_drift.json → AG_MIN, e0v4b CA0/CB0/CD0/CD1/RA2/RB2/…) | identical | identical apart from timing/paths | 7 s | 118 MB | 14 / **6** | −3.6e-9 (RA2); CD1 −9.4e-15 |
| psi3ip (psi3ip.json) | identical | identical | 4 s | 90 MB | 4 / **2** | −3.0e-9 (psi3_f1 both ends); f2 +3.1e-9, f3 +2.1e-7 pass |
| mod_gram2 g1s4 (gram8_g1s4.json) | identical | identical apart from timing | 82 s | 165 MB | 6 / 0 | +1.3e-16 (tagged f1/f2 entries contain no ψ̂₃; unchanged) |
| bloop_pair (pair_f3.json) | identical | identical | 35 s | 165 MB | 5 / **2** | −2.4e-10 (gB.1); g0/gA/h2c pass at about +5e-11 |
| bg2 g3 (gram7_g3.json, input to bloop.json) | identical | identical apart from timing | 27 s | 164 MB | no direct tags | – |
| bloop_rem (rem.json, input to bloop.json) | identical | identical | 4 s | 96 MB | no direct tags | – |
| bloop_forms (bloop.json; post-processor, no jets) | tagged fields identical; untagged float fields differ in the last bits (numpy eig, Q1 abs_upper +1 ulp) | identical | 0.2 s | 58 MB | 2 / **5** | −1.2e-8 (alpha2_remainders.r2) |
| lem_integrals (lem_integrals.json) | identical | identical | 3 s | 99 MB | 31 / **12** | −2.3e-8 (Pc0_2); the strip/κ entries are unchanged |

The failing list, with Lean line, literal, old and new value, and room, is `out/compare.md`, section "Tags: FAIL (73)".
- cubic: 44 monomial sups in regions 0–1, 1–2, 2–4, 8–12, 12–16.25 and 16.25–31.25;
- lem_integrals: e1_*, e2_*, Pq0_*, Pc0_*;
- bloop: H33*e23 (both ends), Qfull abs_upper, alpha2_remainders r1 and r2;
- pair_f3: gB (both ends);
- psi3ip: psi3_f1 (both ends);
- e0v4b: ALIN_sq, ALIN_AB, CA0, CB0, CD0, CD1, RA2, RB2.

## Not checked: downstream, and not in the task list
- **e0_lemma_consts.json** (10 tags) and the e0v4b constants N3P, GABN, LOOPC, HOB, H12AB, H12B (6 tags) were not recomputed.
  - They are downstream of gram7_g3, pair_f3, bloop.json, lem_integrals and the ibp chain. `ibp_consts.py` reads the old `step3nl/psi3ip.json` and `step3nl/h2res.json`.
  - The stop rule had already triggered.
  - Their "lemma" literals (0.01607, 5.72, 7.52) have large room; their kind=c copies are 1 ulp, so they would fail the same way.
- **Other C^3-jet importers found by grep, not in the F-1 list and not rerun:**
  - `v4bcert/e2_consts.py`, `e2_nlin_regions.py`, `r2_strip_ibp.py` (feeds 6 Lean tags);
  - `q2_ip.py`, `n3_forcing.py`, `dmod_norms.py`, `nlin_E2.py`, `agent_mod/ibp/ibp_consts.py` (via psi3ip/h2res JSON), `h2res.py` (S2 residual; c4switch covers it per R_SDDEF), `garding_cert.py` (profile-only per R_SDDEF).
  - A follow-up should rerun these the same way.

## Reproduce
For each stage: `python3 -I -B stages.py <stage> c3 1`, then `... c4 1`, then `... c4 2` (or run `tools/run_all.sh`). Then run `python3 -I -B tools/compare.py && python3 -I -B tools/table.py`.
The whole set takes about 10 minutes.
