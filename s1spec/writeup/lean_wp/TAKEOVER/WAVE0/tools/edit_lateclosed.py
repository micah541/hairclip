#!/usr/bin/env python3
"""WAVE0 task 4: remove `set_option maxHeartbeats 1600000` from Glue/LateClosedInst.lean by splitting
`energyU_contOn_of_U1dV` into two helper lemmas (statement of the theorem unchanged). usage: edit_lateclosed.py <file>"""
import sys
p = sys.argv[1]; s = open(p, encoding='utf-8').read()
def rep(old, new, n=1):
    global s
    assert s.count(old) == n, (old[:80], s.count(old)); s = s.replace(old, new)
helpers = open(sys.argv[2], encoding='utf-8').read()
rep('''set_option maxHeartbeats 1600000 in
/-- **Joint continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)`**''', helpers + '''/-- **Joint continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)`**''')
start = '''  have hsD : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)),
      sDer j (B.v τ) s = pxk j G (τ, s) -
        cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * (pExp ^ j * Real.exp (pExp * s)) := by
    intro τ hτ s hs'''
assert s.count(start) == 1
i = s.index(start); j = s.index('  -- the integrand on the moving region')
s = s[:i] + '''  have hsD : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)),
      sDer j (B.v τ) s = pxk j G (τ, s) -
        cU * B.alpha B.τ₁ * (B.lam τ / B.lam1) ^ pExp * (pExp ^ j * Real.exp (pExp * s)) := by
    intro τ hτ
    refine sDer_v_eq_pxk_of_chart hW'o hG h1 (hlp τ hτ) j (fun s' hs' => ?_)
      (fun s' hs' => hmemW τ hτ s' hs'.1.le hs'.2.le)
    have hy : Real.exp s' ∈ Icc yG0 (B.Ymax τ) := by
      refine ⟨?_, ?_⟩
      · have := Real.exp_lt_exp.2 hs'.1; rw [Real.exp_log (by norm_num)] at this
        unfold yG0; exact this.le
      · have := Real.exp_lt_exp.2 hs'.2; rw [Real.exp_log (hYp τ hτ)] at this
        exact this.le
    exact hfeq (τ, Real.exp s') ⟨hτ, hy⟩
''' + s[j:]
i = s.index('  have hFcc : ContinuousOn Fc R3 := by'); j = s.index('  -- clamping to a globally continuous integrand')
s = s[:i] + '''  have hFcc : ContinuousOn Fc R3 :=
    integrandU_continuousOn_of_chart hW'o hG h1 hc hlc hlp j fun τ hτ s hs1 hs2 =>
      hmemW τ hτ s hs1 (hs2.trans (huY τ hτ).le)
''' + s[j:]
rep('''/-- info: 'CWFlow.Hairclip.Glue.energyU_contOn_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/''',
'''/-- info: 'CWFlow.Hairclip.Glue.sDer_v_eq_pxk_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sDer_v_eq_pxk_of_chart
/-- info: 'CWFlow.Hairclip.Glue.integrandU_continuousOn_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integrandU_continuousOn_of_chart
/-- info: 'CWFlow.Hairclip.Glue.energyU_contOn_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/''')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
