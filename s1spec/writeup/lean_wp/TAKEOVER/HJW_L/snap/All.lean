import CWFlow.Hairclip.HJW.Defs
import CWFlow.Hairclip.HJW.Phi
import CWFlow.Hairclip.HJW.Num
import CWFlow.Hairclip.HJW.Window
import CWFlow.Hairclip.HJW.Bridge

/-!
# HJW: aggregator (TAKEOVER HJW_L)

`HJW/Defs` (`HJWCert`, option U), `HJW/Phi` (the `L`-part `Φ`), `HJW/Num` (numbers), `HJW/Window` (time integration),
`HJW/Bridge` (`hjw_of_trajHyp`, `hjw_int_of_chart`, `hjw_bsCanon`). Records: `writeup/lean_wp/TAKEOVER/HJW_L/`.
-/

set_option pp.parens true in
#check @CWFlow.Hairclip.HJW.hjw_of_trajHyp
set_option pp.parens true in
#check @CWFlow.Hairclip.HJW.hjw_bsCanon
