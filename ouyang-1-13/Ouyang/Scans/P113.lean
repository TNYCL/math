module

public import Ouyang.Scans.P109
public import Ouyang.Tables.P113

/-!
113 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows113_9 : throughout 9 12 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_13 : throughout 13 16 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_17 : throughout 17 20 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_21 : throughout 21 24 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_25 : throughout 25 28 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_29 : throughout 29 29 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_30 : throughout 30 30 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_31 : throughout 31 31 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_32 : throughout 32 32 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_33 : throughout 33 33 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_34 : throughout 34 34 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_35 : throughout 35 35 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_36 : throughout 36 36 (scanRow bank113 113) = true := by
  decide +kernel

private theorem rows113_37 : throughout 37 37 (scanRow bank113 113) = true := by
  decide +kernel

public theorem eliminated113 : Eliminated 113 :=
  clear_prime verified113 <|
    adjacent rows113_9 <|
    adjacent rows113_13 <|
    adjacent rows113_17 <|
    adjacent rows113_21 <|
    adjacent rows113_25 <|
    adjacent rows113_29 <|
    adjacent rows113_30 <|
    adjacent rows113_31 <|
    adjacent rows113_32 <|
    adjacent rows113_33 <|
    adjacent rows113_34 <|
    adjacent rows113_35 <|
    adjacent rows113_36 <|
    rows113_37

end Ouyang.Scans
