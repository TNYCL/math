module

public import Ouyang.Scans.P071
public import Ouyang.Tables.P073

/-!
73 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows73_9 : throughout 9 12 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_13 : throughout 13 16 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_17 : throughout 17 17 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_18 : throughout 18 18 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_19 : throughout 19 19 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_20 : throughout 20 20 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_21 : throughout 21 21 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_22 : throughout 22 22 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_23 : throughout 23 23 (scanRow bank73 73) = true := by
  decide +kernel

private theorem rows73_24 : throughout 24 24 (scanRow bank73 73) = true := by
  decide +kernel

public theorem eliminated73 : Eliminated 73 :=
  clear_prime verified73 <|
    adjacent rows73_9 <|
    adjacent rows73_13 <|
    adjacent rows73_17 <|
    adjacent rows73_18 <|
    adjacent rows73_19 <|
    adjacent rows73_20 <|
    adjacent rows73_21 <|
    adjacent rows73_22 <|
    adjacent rows73_23 <|
    rows73_24

end Ouyang.Scans
