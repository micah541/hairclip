"""derives gen_c4.py from the unmodified generator gen_modm.py by exact, counted text replacements:
 (i) certificate paths -> out/cert (C^4 rerun, falling back to the pinned file when the stage did not change it);
 (ii) an ingredient keeps its CURRENT Lean literal when that still covers the certified C^4 double; otherwise the new literal is the C^4 double
      padded outward by PAD (relative) and rounded outward to 12 significant digits;
 (iii) a closed fact that fails with a right-hand side equal to a single field of eiC / e02C / Cells.Table is recorded as a BUMP request (exit code 7)."""
import os
H = os.path.dirname(os.path.abspath(__file__)); s = open(H + '/gen_modm.py').read()
def rep(a, b, n=1):
    global s
    assert s.count(a) == n, (a, s.count(a)); s = s.replace(a, b)
rep("LEAN = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/'", "LEAN = os.environ['RP_LEAN'] + '/'")
rep("OUTD = os.path.join(os.path.dirname(HERE), 'out')", "OUTD = os.environ['RP_OUT']\nPADQ = Fr(os.environ.get('RP_PAD', '1e-6'))\nOLDL = open(os.environ['RP_OLDCONST'], encoding='utf-8').read()\n"
    "OLDC = {m.group(1): Fr(m.group(2)) for m in re.finditer(r'^  (\\w+) := ([-+0-9.eE]+)\\s*$', OLDL[OLDL.index('def modC : ModC where'):], re.M)}\n"
    "CERT = '/home/claude/s1spec/step3nl_v4c_c4repad/out/cert/step3nl_v4c/'\ndef cp_(p):\n    q = p.replace(V, CERT)\n    return q if os.path.exists(q) else p")
rep("SHA = {k: hashlib", "SRC = {k: cp_(p) for k, p in SRC.items()}\nCHG = []\nSHA = {k: hashlib")
rep("def tag(src, key", """def keep(name, raw_w, raw, up):
    \"\"\"current literal if it covers the certified double(s) `raw`; else raw padded outward by PADQ, 12 digits outward\"\"\"
    from modm_dsl import dec_round
    o = OLDC.get(name)
    # the producers print float(z.upper()) (round to nearest, RM1b F-3): "covers" = beyond the double widened by one ulp
    rw = raw if raw_w is not None and raw_w == raw else (U(raw) if up else Dn(raw))
    if o is not None and (o >= rw if up else o <= rw):
        return o
    x = Fr(raw); x = x + abs(x) * PADQ if up else x - abs(x) * PADQ
    n = dec_round(x, 12, up); CHG.append((name, o, raw, n, up)); return n


def tag(src, key""")
rep("    lit = cpu(w) if up else cpd(w)\n    return R.add(name, lit, doc, tag(src, key, float(raw), lit, 'up' if up else 'down'))",
    "    lit = keep(name, w, Fr(raw), up)\n    return R.add(name, lit, doc, tag(src, key, float(raw), lit, 'up' if up else 'down'))")
rep("    lit = cpu(val) if up else cpd(val)\n    return R.add(name, lit, doc + ' (derived", "    lit = cpu(val) if up else cpd(val)\n    o_ = OLDC.get(name)\n    if o_ is not None and (o_ >= val if up else o_ <= val) and abs(o_ - val) <= abs(val) * Fr(1, 10 ** 19) * 2:\n        lit = o_\n    return R.add(name, lit, doc + ' (derived")
rep("cpu(w13), '`|⟨f₁", "keep('g13', w13, w13, True), '`|⟨f₁"); rep("cpu(w23), '`|⟨f₂", "keep('g23', w23, w23, True), '`|⟨f₂")
rep("LY['psif3'][0], cpu(w13), 'up'", "LY['psif3'][0], keep('g13', w13, w13, True), 'up'"); rep("LY['psif3'][1], cpu(w23), 'up'", "LY['psif3'][1], keep('g23', w23, w23, True), 'up'")
rep("    lo_w = Dn(P3[key][0]) - U(SP[sk]); hi_w = U(P3[key][1]) + U(SP[sk])\n", "    lo_w = Dn(P3[key][0]) - U(SP[sk]); hi_w = U(P3[key][1]) + U(SP[sk])\n    lo_l = keep(name + 'lo', lo_w, lo_w, False); hi_l = keep(name + 'hi', hi_w, hi_w, True)\n")
rep("cpd(lo_w)", "lo_l", 2); rep("cpu(hi_w)", "hi_l", 2)
rep("    llo = min(cpd(iv.lo), cpd(Dn(GB[k][0]))); lhi = max(cpu(iv.hi), cpu(U(GB[k][1])))", "    llo = keep(name + 'lo', iv.lo, iv.lo, False); lhi = keep(name + 'hi', iv.hi, iv.hi, True)")
rep("U(lc['n3_proj']['n3_123_intersectedG33'])", "keep('N3Pi', None, Fr(lc['n3_proj']['n3_123_intersectedG33']), True)", 2)
rep("SABR2 = R.add('stripABR2', cpu(U(J['r2']['STRIP_AB_R2']))", "SABR2 = R.add('stripABR2', OLDC['stripABR2']")
rep("J['r2']['STRIP_AB_R2'], cpu(U(J['r2']['STRIP_AB_R2'])), 'up'", "J['r2']['STRIP_AB_R2'], OLDC['stripABR2'], 'up'")
rep("for f in ('gen_modm.py', 'modm_dsl.py')}", "for f in ('gen_c4.py', 'modm_dsl.py')}")
rep("print('emitted Const.lean", "seen_ = {}\nfor n_, o_, r_, l_, u_ in CHG: seen_[n_] = dict(old=dec_str(o_), c4_raw=float(r_), new=dec_str(l_), dir='up' if u_ else 'down')\njson.dump(seen_, open(os.path.join(OUTD, 'changed.json'), 'w'), indent=1)\nprint('emitted Const.lean")
open(H + '/gen_c4.py', 'w').write(s)
d = open(H + '/modm_dsl.py').read()
a = "        if not ok:\n            raise AssertionError(f'FACT FAILS"
assert d.count(a) == 1
d = d.replace(a, "        if not ok:\n            import re as _re, sys as _s, os as _o, json as _j\n            if _re.fullmatch(r'(CE|C2)\\.\\w+|C\\.(stripBR2|qblSup|stripABR2)', b.l):\n                _j.dump(dict(fact=name, field=b.l, need=str(a.v), have=str(b.v)), open(_o.path.join(_o.environ['RP_OUT'], 'bump.json'), 'w')); print('BUMP', b.l, float(a.v), float(b.v)); _s.exit(7)\n            raise AssertionError(f'FACT FAILS")
os.makedirs(H + '/c4', exist_ok=True); open(H + '/c4/modm_dsl.py', 'w').write(d); os.replace(H + '/gen_c4.py', H + '/c4/gen_c4.py')
