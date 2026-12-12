# LU_GK3 log
- Read LU_PLAN G-K row, R_W2LU F-3/N-9, QHGhat/QHDefs, LU_GK gate, u_export.json (read-only).
- Wrote tools/gk3_ghat_inputs.py (own derivation; no import of chain g_weight/GG).
- Run 1 and run 2 (python3 -I -B, nice 19, PYTHONHASHSEED=0): byte-identical, sha256 6ced1e38a19e5e755146eac08326226d66abc546c0c6761762f5c5739191d303 (out/gk3_ghat_inputs.json). ~16 s, peak RSS 80.7 MB.
- N-9: copied tables_exact.pkl to out/ (sha 861e3ac8b0bab6edec62221b299e3f80d543a8263fc83baa7fe6804c30e0ce17, = LU_GK recorded hash; original untouched).
