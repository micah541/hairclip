# d1_export_L2c: report (tag v4c_d1export_L2c, 28 Nov 2026)

ROUTE_OUT2 §2 (option 1). Certified python-flint arb (prec 200 for fields, outward). Not pinned in any manifest. Labels: [cert].

## Result
- Outer level-2 block re-exported with 4**p (outer_L2.py:100 omission fixed in the Lean-mode enumeration), mu02 = 131/20, mu12 = 463/100,
  delta_(2,4) = 423/10000, chain mu = 131/1000, delta_T5 = 93/10^7, T5 as one sup (new field `F4/outer/2/T5comb` = 1.5598212566782e-10).
- Lean-mode kappa_2 [cert] = 6.2268234120e-9 / 3.9111886711e-8 / 1.2213761013e-5 = 0.99930 / 0.99916 / 0.98378 of SAlit; reserve 0.249523 <= 1/4.
- 62 fields byte-equal to d1_export_L2b.json (asserted); changed exactly: cls02/cls12/cls22 sup_w, cls23/K, cls222/K; new T5comb (68 fields).
- U0 gate and replay v6: all 10 level-2 targets PASS (other targets' values unchanged). Double runs byte-identical (export and replay).

## Files
- `out/d1_export_L2c.json` sha256 0d1b59a44d5fa445af43b85ec539fac99940a8508f7fc89cdb62b46b355431b6 (args block, 44 input sha256)
- `out/d1_tree_L2c_v6.json` 71f35a2c..., `out/u0/u0_d9.json` 105234e2..., `out/run1/`, `logs/`, `SHA256SUMS`, `LOG.md`
- `tools/l2tree.py` d261dcaf..., backup `tools/l2tree_pre_L2c.py` (= L2b, 61217325), `tools/tagcheck.py`
Run: `cd /home/claude/s1spec/step3nl_v4c_d1export_L2c && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/l2tree.py --mode export|replay|u0)`

## Limits
- Inputs as L2b plus the addendum json (unpinned); this export is unpinned.
- The free parameters are not Num fields; the Lean D3 fork must use them verbatim (exact rationals in `tree.model.outer_shares`).
