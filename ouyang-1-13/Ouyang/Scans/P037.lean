module

public import Ouyang.Scans.P031
public import Ouyang.Tables.P037

/-!
37 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows37_9 : throughout 9 9 (scanRow bank37 37) = true := by
  decide +kernel

private theorem rows37_10 : throughout 10 10 (scanRow bank37 37) = true := by
  decide +kernel

private theorem rows37_11 : throughout 11 11 (scanRow bank37 37) = true := by
  decide +kernel

private theorem rows37_12 : throughout 12 12 (scanRow bank37 37) = true := by
  decide +kernel

public theorem eliminated37 : Eliminated 37 :=
  clear_prime verified37 <|
    adjacent rows37_9 <|
    adjacent rows37_10 <|
    adjacent rows37_11 <|
    rows37_12

end Ouyang.Scans
