module

public import Ouyang.Scans.P041
public import Ouyang.Tables.P043

/-!
43 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows43_9 : throughout 9 9 (scanRow bank43 43) = true := by
  decide +kernel

private theorem rows43_10 : throughout 10 10 (scanRow bank43 43) = true := by
  decide +kernel

private theorem rows43_11 : throughout 11 11 (scanRow bank43 43) = true := by
  decide +kernel

private theorem rows43_12 : throughout 12 12 (scanRow bank43 43) = true := by
  decide +kernel

private theorem rows43_13 : throughout 13 13 (scanRow bank43 43) = true := by
  decide +kernel

private theorem rows43_14 : throughout 14 14 (scanRow bank43 43) = true := by
  decide +kernel

public theorem eliminated43 : Eliminated 43 :=
  clear_prime verified43 <|
    adjacent rows43_9 <|
    adjacent rows43_10 <|
    adjacent rows43_11 <|
    adjacent rows43_12 <|
    adjacent rows43_13 <|
    rows43_14

end Ouyang.Scans
