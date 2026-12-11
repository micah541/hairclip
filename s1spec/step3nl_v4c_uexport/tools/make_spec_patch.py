#!/usr/bin/env python3
"""Write out/Spec_lean.patch: the LemmaU/Spec.lean literal edits implied by u_export (zone-III minimal pad, rampN2, new Z1R and Ghat
literals), as a unified diff against the repo HEAD blob.  NOT applied.  Reads u_export.json and `git show HEAD:<Spec.lean>` only."""
import sys, json, subprocess, difflib, argparse, hashlib
ap = argparse.ArgumentParser(); ap.add_argument('--inp', required=True); ap.add_argument('--out', required=True); A_ = ap.parse_args()
raw = open(A_.inp, 'rb').read(); E = json.loads(raw); SHA = hashlib.sha256(raw).hexdigest()
REPO = '/mnt/c/Users/micahw/hairclip'; REL = 'lean/CWFlow/Hairclip/LemmaU/Spec.lean'
head = subprocess.run(['git', '-C', REPO, 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
assert head == E['repo']['head']
blob = subprocess.run(['git', '-C', REPO, 'rev-parse', 'HEAD:' + REL], capture_output=True, text=True, check=True).stdout.strip()
assert blob == E['repo']['blobs'][REL], 'Spec.lean blob differs from the export record'
src = subprocess.run(['git', '-C', REPO, 'show', 'HEAD:' + REL], capture_output=True, text=True, check=True).stdout
Z = E['zone3_pad']; b0, b1, bz = Z['box']; N = Z['N2']; FL = E['fields']
def dec(s):                                    # 'a.bce-k' -> plain decimal text as Lean source (exact)
    from decimal import Decimal
    t = format(Decimal(s), 'f'); return t.rstrip('0').rstrip('.') if '.' in t else t
B0, B1, BZ = dec(b0), dec(b1), dec(bz); assert B0 == '0.10032'
NN = ['8.289e-5', dec(N[1]), dec(N[2]), dec(N[3])]
from fractions import Fraction
assert Fraction(NN[0].replace('e-5', '')) / 100000 == Fraction(dec(N[0]))
Z1R = dec(Z['Z1R']); GH = {k: dec(FL['Ghat_%s' % k]['lit']) for k in ('00', '10', '11', '20', '21', '22')}
new = src
rep = [("`|y f_y| ≤ 0.41974`, `|z₀| ≤ 0.014291`. Producer: none (OPEN: P-f, D5a from B4 + (H5), module M15). -/",
        "`|y f_y| ≤ %s`, `|z₀| ≤ %s` (u_export minimal pad +0.1 %%, was 0.41974 / 0.014291; b0 unchanged). Producer: none\n(OPEN: P-f, D5a from B4 + (H5), module M15). -/" % (B1, BZ)),
       ("|B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 0.41974 ∧ |B.v τ y| ≤ 0.014291", "|B.f τ y| ≤ %s ∧ |B.fD τ y| ≤ %s ∧ |B.v τ y| ≤ %s" % (B0, B1, BZ)),
       ("/-- Outer-ramp norms `N² ≤ (8.280e-5, 0.10149, 1.3567, 25350)` (`LU:341`; CERT-Z `DeltaR_detail.N_sq`). -/",
        "/-- Outer-ramp norms `N² ≤ (%s, %s, %s, %s)` (u_export minimal pad of CERT-Z `DeltaR_detail.N_sq` = (8.280e-5, 0.10149,\n1.3567, 25350), `LU:341`). -/" % tuple(NN)),
       ("  | 0 => 8.280e-5\n  | 1 => 0.10149\n  | 2 => 1.3567\n  | _ => 25350", "  | 0 => %s\n  | 1 => %s\n  | 2 => %s\n  | _ => %s" % tuple(NN))]
for a, b in rep:
    assert new.count(a) == 1, a
    new = new.replace(a, b)
anchor = "/-- `q = (1 − 4ā)⁻¹` (`LU:59`). -/"
assert new.count(anchor) == 1
add = ("/-- Zone III `|z₁| ≤ b₁ + p U₁(379.5) ≤ Z1R` at `b₁ = %s` (u_export; replaces the 0.50786 of the gate, which is below\n"
       "`b₁ + pU₁` already at `b₁ = 0.41974`).\n%s -/\ndef Z1R : ℝ := %s\n\n"
       "/-- Field-route `Ĝ_jk` (closed arithmetic from the A-sup / Γ / κ fields and the exact tables; level 2 with the merged Young\n"
       "steps, ε = 1/10). Replaces NumU `Ĝ₂₂ = 348342`, which violates (R2) (threshold 348341.82).\n%s -/\n"
       "def GhatU : ℕ → ℕ → ℝ\n  | 0, _ => %s\n  | 1, 0 => %s\n  | 1, _ => %s\n  | _, 0 => %s\n  | _, 1 => %s\n  | _, _ => %s\n\n"
       % (B1, '@cert file=s1spec/step3nl_v4c_uexport/out/u_export.json key=zone3_pad/Z1R lit=%s dir=up kind=c (closed arithmetic: b1 + fields/pU1_3795)' % Z1R, Z1R,
          FL['Ghat_22']['cert_tag'], GH['00'], GH['10'], GH['11'], GH['20'], GH['21'], GH['22']))
new = new.replace(anchor, add + anchor)
d = difflib.unified_diff(src.splitlines(True), new.splitlines(True), 'a/' + REL, 'b/' + REL)
hdr = '# u_export (tag %s): proposed LemmaU/Spec.lean literal edits, NOT applied. Base: HEAD %s blob %s; export sha256 %s\n' % (E['tag'], head[:12], blob, SHA)
hdr += '# Consumers of zoneIIIBox_input / rampNorms_input (Glue/A3Improve.lean, Glue/A4Wire.lean, untracked Glue/EndgameCanon5.lean) use the names only.\n'
open(A_.out, 'w', newline='\n').write(hdr + ''.join(d))
print('patch written', A_.out)
