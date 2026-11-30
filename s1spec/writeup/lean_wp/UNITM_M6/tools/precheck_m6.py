"""Exact-rational precheck of the numeric facts used by UNITM_M6 (R-2 and M6a). Fractions only."""
from fractions import Fraction as F
import json, sys
AG = F("0.9688182656730425")  # E02S/Const.lean:788 e02C.AG_MIN
nodes = {
  "six_ag_lt: 6(1-AG_MIN) < 1": 6*(1-AG) < 1,
  "value 6(1-AG_MIN)": str(float(6*(1-AG))),
  "alpha/2 in drift ball: 5e-4/2 <= 2.5e-4": F("5e-4")/2 <= F("2.5e-4"),
  "jet box inside slice ball: 0.02 < 1/40": F("0.02") < F(1,40),
  "strip: S0+S1 <= 0.04 from 0.02+0.02": F("0.02")+F("0.02") == F("0.04"),
  "ku slack: 3*2*0.02 - 1/40 >= 0 (coefficient of |k|)": 6*F("0.02") - F(1,40) >= 0,
  "off sign: (5e-4)^2 > 0": F("5e-4")**2 > 0,
}
ok = all(v for k,v in nodes.items() if isinstance(v,bool))
print(json.dumps({"nodes":{k:(v if isinstance(v,(bool,str)) else str(v)) for k,v in nodes.items()},"all_ok":ok},indent=1))
sys.exit(0 if ok else 1)
