module

public import Ouyang.Scans.P083
public import Ouyang.Tables.P089

/-!
89 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows89_9 : throughout 9 12 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_13 : throughout 13 16 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_17 : throughout 17 20 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_21 : throughout 21 21 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_22 : throughout 22 22 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_23 : throughout 23 23 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_24 : throughout 24 24 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_25 : throughout 25 25 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_26 : throughout 26 26 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_27 : throughout 27 27 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_28 : throughout 28 28 (scanRow bank89 89) = true := by
  decide +kernel

private theorem rows89_29 : throughout 29 29 (scanRow bank89 89) = true := by
  decide +kernel

public theorem eliminated89 : Eliminated 89 :=
  clear_prime verified89 <|
    adjacent rows89_9 <|
    adjacent rows89_13 <|
    adjacent rows89_17 <|
    adjacent rows89_21 <|
    adjacent rows89_22 <|
    adjacent rows89_23 <|
    adjacent rows89_24 <|
    adjacent rows89_25 <|
    adjacent rows89_26 <|
    adjacent rows89_27 <|
    adjacent rows89_28 <|
    rows89_29

end Ouyang.Scans
