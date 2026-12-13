module

public import Ouyang.Scans.P107
public import Ouyang.Tables.P109

/-!
109 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows109_9 : throughout 9 12 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_13 : throughout 13 16 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_17 : throughout 17 20 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_21 : throughout 21 24 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_25 : throughout 25 28 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_29 : throughout 29 29 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_30 : throughout 30 30 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_31 : throughout 31 31 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_32 : throughout 32 32 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_33 : throughout 33 33 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_34 : throughout 34 34 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_35 : throughout 35 35 (scanRow bank109 109) = true := by
  decide +kernel

private theorem rows109_36 : throughout 36 36 (scanRow bank109 109) = true := by
  decide +kernel

public theorem eliminated109 : Eliminated 109 :=
  clear_prime verified109 <|
    adjacent rows109_9 <|
    adjacent rows109_13 <|
    adjacent rows109_17 <|
    adjacent rows109_21 <|
    adjacent rows109_25 <|
    adjacent rows109_29 <|
    adjacent rows109_30 <|
    adjacent rows109_31 <|
    adjacent rows109_32 <|
    adjacent rows109_33 <|
    adjacent rows109_34 <|
    adjacent rows109_35 <|
    rows109_36

end Ouyang.Scans
