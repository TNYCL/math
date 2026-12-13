module

public import Ouyang.Scans.P079
public import Ouyang.Tables.P083

/-!
83 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows83_9 : throughout 9 12 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_13 : throughout 13 16 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_17 : throughout 17 20 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_21 : throughout 21 21 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_22 : throughout 22 22 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_23 : throughout 23 23 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_24 : throughout 24 24 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_25 : throughout 25 25 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_26 : throughout 26 26 (scanRow bank83 83) = true := by
  decide +kernel

private theorem rows83_27 : throughout 27 27 (scanRow bank83 83) = true := by
  decide +kernel

public theorem eliminated83 : Eliminated 83 :=
  clear_prime verified83 <|
    adjacent rows83_9 <|
    adjacent rows83_13 <|
    adjacent rows83_17 <|
    adjacent rows83_21 <|
    adjacent rows83_22 <|
    adjacent rows83_23 <|
    adjacent rows83_24 <|
    adjacent rows83_25 <|
    adjacent rows83_26 <|
    rows83_27

end Ouyang.Scans
