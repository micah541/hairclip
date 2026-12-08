#!/usr/bin/env python3
"""Task S1: independent replay of the step-3 branch-and-bound cell bounds.

Read-only with respect to s1spec/. Loads the environment recorded in
rate_table_fin13v4c_a0.00015.json (args.env) BEFORE importing the verifier, then
replays bb.bound_cell for the 10 march cells (floors=True) and the tail anchor
(floors=False), in the original oracle order so the CEM seed chain is identical.

Exit 0 iff recomputed_ub <= certified_U for all 11 cells.
Usage:  python verify_cells_bnb.py [--json]     (--json prints the summary on stdout;
        the summary is also written to cells_a15_summary.json when the location is writable)
"""
import json
import os
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / "s1spec" / "step3nl_v4c" / "verifier"
TABLE = ROOT / "s1spec" / "step3nl_v4c" / "runs" / "P" / "rate_table_fin13v4c_a0.00015.json"
OUT = Path(__file__).resolve().parent / "cells_a15_summary.json"

tab = json.load(open(TABLE))
for k, v in tab["args"]["env"].items():          # environment BEFORE importing verifier
    if v is not None and k not in ("TAG",):
        os.environ[k] = str(v)
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
sys.path.insert(0, str(VER))

import bb  # noqa: E402  (imports constants, rhs_iv, ival)

rows = tab["oracle_rows"]
steps = tab["steps"]
tail = tab["tail"]


def replay(row, seed):
    n_it = 4 if seed is not None else 25
    t0 = time.time()
    r = bb.bound_cell(0.0, row["alpha_hi"], row["Ly_lo"], row["Ly_hi"], tol=5e-4, rtol=0.005,
                      floors=row["floors"], seeds=[seed] if seed is not None else None,
                      cem_iters=n_it)
    return r, round(time.time() - t0, 1)


def main():
    seed = None
    replayed = []
    # rows 0..19: alternate march step (floors=True) / tail attempt (floors=False); the last
    # floors=False row is the accepted tail anchor.  Row 20 is not part of the 11 cells.
    for i, row in enumerate(rows[:20]):
        r, secs = replay(row, seed)
        seed = r["best"]
        replayed.append((i, row, r, secs))
        print(f"row {i:2d} floors={row['floors']!s:5} a={row['alpha_hi']:.4e} certU={row['U']:+.6f} "
              f"recomputed={r['U']:+.6f} leaves={r['nleaf']} {secs}s", flush=True)

    cells, ok_all = [], True
    march_rows = [x for x in replayed if x[1]["floors"]]
    assert len(march_rows) == len(steps) == 10, (len(march_rows), len(steps))
    for st, (i, row, r, secs) in zip(steps, march_rows):
        assert abs(st["alpha_up"] - row["alpha_hi"]) <= 1e-18 * 1 + 1e-12 * row["alpha_hi"]
        certified = st["rate_U"]                      # includes the (<=1e-6) table slack
        ok = r["U"] <= certified
        ok_all &= ok
        cells.append(dict(kind="march", step_idx=st["k"], row=i, aup=st["alpha_up"], lo=st["Ly_lo"],
                          hi=st["Ly_hi"], certified_U=certified, recomputed_ub=r["U"],
                          margin=certified - r["U"], leaf_count=r["nleaf"], floors=True, ok=ok))
    ti, trow, tr, tsecs = [x for x in replayed if not x[1]["floors"]][-1]
    certified = tail["rate_s_U"]
    ok = tr["U"] <= trow["U"] and trow["U"] <= certified + 1e-12 and tr["U"] <= certified + 1e-12
    ok_all &= ok
    cells.append(dict(kind="tail_anchor", step_idx=None, row=ti, aup=trow["alpha_hi"], lo=trow["Ly_lo"],
                      hi=trow["Ly_hi"], certified_U=certified, recomputed_ub=tr["U"],
                      margin=certified - tr["U"], leaf_count=tr["nleaf"], floors=False, ok=ok))

    summary = dict(table=str(TABLE.relative_to(ROOT)).replace("\\", "/"), env=tab["args"]["env"],
                   n_cells=len(cells), all_ok=ok_all, cells=cells)
    text = json.dumps(summary, indent=2)
    try:
        OUT.write_text(text, encoding="utf-8")
        print("wrote", OUT)
    except PermissionError:
        print("# could not write summary file from this process; use --json", file=sys.stderr)
    if "--json" in sys.argv:
        print("JSON_BEGIN"); print(text); print("JSON_END")
    print("ALL CELLS OK" if ok_all else "FAILURE")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
