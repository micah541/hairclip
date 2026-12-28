import CWFlow.Hairclip.S1Ex.Cert
import CWFlow.Hairclip.S1Fine.Check
import CWFlow.Hairclip.S1Fine.Data

/-!
# S1Fine: the tests of the refinement, checked by the kernel
-/

namespace CWFlow.Hairclip.S1Fine

open S1Ex S1Ex.Data

theorem run_ok : runF PM PP Wf E0 = true := by decide +kernel
theorem rad_ok : radOk DD PM PP Wf Rad = true := by decide +kernel

/-- sum and difference of the two runs on the last piece -/
def sum1 (a c : Pol) : Pol := padd a c
def dif1 (a c : Pol) : Pol := padd c (smul (-1) a)

/-! ### Values at `τ₀ = T0/2^80` and slopes for `|τ − τ₀| ≤ 2^−36` -/

theorem sm_ok : evB (sum1 pM114.1.m pP114.1.m) T0 (2 ^ 80) sm (sm + 1) = true := by decide +kernel
theorem sq_ok : evB (sum1 pM114.1.q pP114.1.q) T0 (2 ^ 80) sq (sq + 1) = true := by decide +kernel
theorem vm_ok : evB (dif1 pM114.1.m pP114.1.m) T0 (2 ^ 80) vm (vm + 1) = true := by decide +kernel
theorem vq_ok : evB (dif1 pM114.1.q pP114.1.q) T0 (2 ^ 80) vq (vq + 1) = true := by decide +kernel
theorem dmM : compB (padd (der 1 pM114.1.m) [-cm]) T0 (2 ^ 44) (2 ^ 80) Mm = true := by decide +kernel
theorem dmP : compB (padd (der 1 pP114.1.m) [-cm]) T0 (2 ^ 44) (2 ^ 80) Mm = true := by decide +kernel
theorem dqM : compB (padd (der 1 pM114.1.q) [-cq]) T0 (2 ^ 44) (2 ^ 80) Mq = true := by decide +kernel
theorem dqP : compB (padd (der 1 pP114.1.q) [-cq]) T0 (2 ^ 44) (2 ^ 80) Mq = true := by decide +kernel

end CWFlow.Hairclip.S1Fine
