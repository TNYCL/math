module

public import Ouyang.Slices
public import Ouyang.Tables.P029

/-!
29 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows29_9 : throughout 9 9 (scanRow bank29 29) = true := by
  decide +kernel

public theorem eliminated29 : Eliminated 29 :=
  clear_prime verified29 <|
    rows29_9

end Ouyang.Scans
