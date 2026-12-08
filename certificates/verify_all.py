"""Master Phase 4 external certificate verification runner.

Runs all consolidated, bug-fixed arb verifiers plus numerics_table.py checks:
  1. certificates/arb_print.py (selftest)
  2. certificates/cert1_s1/verify_s1.py
  3. certificates/cert2_coercivity/verify_coercivity.py
  4. certificates/cert3_tables/verify_tables_and_fixes.py
  5. certificates/cert4_step4/verify_gamma0_and_curvjets.py
  6. numerics_table.py --selftest
  7. numerics_table.py --strict --require-pin
  8. SHA-256 verification of all entries in certificates/MANIFEST_addendum.json
"""
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERTS = ROOT / "certificates"
NUM_TABLE = ROOT / "s1spec" / "writeup" / "lean_plan" / "tools" / "numerics_table.py"


def verify_manifest_addendum():
    manifest_path = CERTS / "MANIFEST_addendum.json"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    entries = data["pinned_files"]
    for ent in entries:
        p = ROOT / ent["path"]
        assert p.is_file(), f"Missing pinned file: {p}"
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == ent["sha256"], f"SHA-256 mismatch for {ent['path']}: {actual} != {ent['sha256']}"
    print(f"[manifest] Verified SHA-256 of all {len(entries)} files in MANIFEST_addendum.json: OK")


def run_step(label, cmd, summarize_tail=False):
    t0 = time.time()
    print(f"=== {label} ===", flush=True)
    proc = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
    dt = time.time() - t0
    out_lines = proc.stdout.strip().splitlines()
    if summarize_tail and len(out_lines) > 15:
        for line in out_lines[-10:]:
            print(line)
    else:
        if proc.stdout:
            print(proc.stdout.rstrip())
    if proc.stderr:
        print(proc.stderr.rstrip(), file=sys.stderr)
    if proc.returncode != 0:
        raise SystemExit(f"FAILED ({proc.returncode}) in {label} after {dt:.1f}s")
    print(f"--- {label}: PASS ({dt:.1f}s) ---\n", flush=True)


def main():
    t_start = time.time()
    py = sys.executable
    verify_manifest_addendum()
    run_step("arb_print selftest", [py, str(CERTS / "arb_print.py")])
    run_step("cert1_s1", [py, str(CERTS / "cert1_s1" / "verify_s1.py")])
    run_step("cert2_coercivity", [py, str(CERTS / "cert2_coercivity" / "verify_coercivity.py")])
    run_step("cert3_tables", [py, str(CERTS / "cert3_tables" / "verify_tables_and_fixes.py")])
    run_step("cert4_step4", [py, str(CERTS / "cert4_step4" / "verify_gamma0_and_curvjets.py")])
    run_step("numerics_table --selftest", [py, str(NUM_TABLE), "--selftest"])
    run_step("numerics_table --strict --require-pin", [py, str(NUM_TABLE), "--strict", "--require-pin"], summarize_tail=True)
    print(f"ALL PHASE 4 CERTIFICATE CHECKS PASSED in {time.time() - t_start:.1f}s")


if __name__ == "__main__":
    main()
