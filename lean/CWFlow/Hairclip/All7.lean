import CWFlow.Hairclip.All6
import CWFlow.Hairclip.Far.SlopeEqInst
import CWFlow.Hairclip.Flux2.Flux2
import CWFlow.Hairclip.Glue.EndgameCanon2
import CWFlow.Hairclip.LemmaU.Profile
import CWFlow.Hairclip.Sonnet.EndgameNumbers
import CWFlow.Hairclip.Sonnet.Gamma0Checks
import CWFlow.Hairclip.Sonnet.RampBoxProof
import CWFlow.Hairclip.Traj.JoinE02
import CWFlow.Hairclip.Traj.StateBoxes
import CWFlow.Hairclip.Flux2.ConstsR
import CWFlow.Hairclip.Flux3.All
import CWFlow.Hairclip.Flux3.ArithR
import CWFlow.Hairclip.Flux3.Window
import CWFlow.Hairclip.SA.ConstsR
import CWFlow.Hairclip.SA.LeafR
import CWFlow.Hairclip.SAProof.LeafBoxR
import CWFlow.Hairclip.SAProof.LeafR
import CWFlow.Hairclip.TipRay.Transport
import CWFlow.Hairclip.TipRay.Gen
import CWFlow.Hairclip.TipRay.Crude
import CWFlow.Hairclip.TipRay.CE
import CWFlow.Hairclip.TipRay.Jets
import CWFlow.Hairclip.TipRay.JetsShrinker
import CWFlow.Hairclip.TipRay.JetsSimp
import CWFlow.Hairclip.Traj.RepSlice
import CWFlow.Hairclip.Traj.ModState
import CWFlow.Hairclip.Traj.EnergyRate
import CWFlow.Hairclip.Traj.AlphaODE
import CWFlow.Hairclip.Traj.TrajCont
import CWFlow.Hairclip.Traj.TrajInit
import CWFlow.Hairclip.Traj.BeBoxInduction
import CWFlow.Hairclip.Traj.EnergyInt
import CWFlow.Hairclip.Traj.TrajCanon
import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.Glue.HairConstsW2
import CWFlow.Hairclip.Glue.EndgameCanon3
import CWFlow.Hairclip.Glue.EndgameCanon3B

-- Takeover waves 0-2 (Dec 8, 2026): re-tune R files, flux (Flux2/ConstsR, Flux3), chart A1-A4 (TipRay),
-- trajectory obligation (Traj), bootstrap constants and endgame steps A/B (Glue).
-- Also the light sinks not reached by All6, so wave-0 dependants are rebuilt.
