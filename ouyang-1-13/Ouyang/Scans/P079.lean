module

public import Ouyang.Scans.P073
public import Ouyang.Tables.P079

/-!
79 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows79_9 : throughout 9 12 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_13 : throughout 13 16 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_17 : throughout 17 20 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_21 : throughout 21 21 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_22 : throughout 22 22 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_23 : throughout 23 23 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_24 : throughout 24 24 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_25 : throughout 25 25 (scanRow bank79 79) = true := by
  decide +kernel

private theorem rows79_26 : throughout 26 26 (scanRow bank79 79) = true := by
  decide +kernel

public theorem eliminated79 : Eliminated 79 :=
  clear_prime verified79 <|
    adjacent rows79_9 <|
    adjacent rows79_13 <|
    adjacent rows79_17 <|
    adjacent rows79_21 <|
    adjacent rows79_22 <|
    adjacent rows79_23 <|
    adjacent rows79_24 <|
    adjacent rows79_25 <|
    rows79_26

end Ouyang.Scans
