module

public import Ouyang.Scans.P029
public import Ouyang.Tables.P031

/-!
31 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows31_9 : throughout 9 9 (scanRow bank31 31) = true := by
  decide +kernel

private theorem rows31_10 : throughout 10 10 (scanRow bank31 31) = true := by
  decide +kernel

public theorem eliminated31 : Eliminated 31 :=
  clear_prime verified31 <|
    adjacent rows31_9 <|
    rows31_10

end Ouyang.Scans
