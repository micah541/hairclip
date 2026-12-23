import CWFlow.HairclipGlue.Cert4Split
open CWFlow CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1 CWFlow.HairclipGlue CWFlow.Hairclip.Cert4Split CWFlow.Hairclip.U1 CWFlow.Hairclip.U1P
theorem ref_main (S : Shrinker) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (hC1 : Main.Cert1_ShrinkerS1L S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC2 : Main.Cert2_LinearCoercivityL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC3 : Main.Cert3_PointwiseTablesL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hG : GaugeLink) (h1 : Main.ClosureSigns) (h2 : EnclosureCert)
    (h3 : Cert4P2 S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) : True := by
  have := hairclip_blowupPi S f3 hTE hdef hC1 hC2 hC3 (cert4Pi_of_links hG h1 h2 h3)
  trivial
#print axioms ref_main
