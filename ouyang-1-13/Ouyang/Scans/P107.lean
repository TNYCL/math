module

public import Ouyang.Scans.P103
public import Ouyang.Tables.P107

/-!
107 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows107_9 : throughout 9 12 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_13 : throughout 13 16 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_17 : throughout 17 20 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_21 : throughout 21 24 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_25 : throughout 25 28 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_29 : throughout 29 29 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_30 : throughout 30 30 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_31 : throughout 31 31 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_32 : throughout 32 32 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_33 : throughout 33 33 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_34 : throughout 34 34 (scanRow bank107 107) = true := by
  decide +kernel

private theorem rows107_35 : throughout 35 35 (scanRow bank107 107) = true := by
  decide +kernel

public theorem eliminated107 : Eliminated 107 :=
  clear_prime verified107 <|
    adjacent rows107_9 <|
    adjacent rows107_13 <|
    adjacent rows107_17 <|
    adjacent rows107_21 <|
    adjacent rows107_25 <|
    adjacent rows107_29 <|
    adjacent rows107_30 <|
    adjacent rows107_31 <|
    adjacent rows107_32 <|
    adjacent rows107_33 <|
    adjacent rows107_34 <|
    rows107_35

end Ouyang.Scans
