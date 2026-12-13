module

public import Ouyang.Scans.P149
public import Ouyang.Tables.P151

/-!
151 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows151_9 : throughout 9 12 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_13 : throughout 13 16 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_17 : throughout 17 20 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_21 : throughout 21 24 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_25 : throughout 25 28 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_29 : throughout 29 32 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_33 : throughout 33 36 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_37 : throughout 37 40 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_41 : throughout 41 44 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_45 : throughout 45 45 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_46 : throughout 46 46 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_47 : throughout 47 47 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_48 : throughout 48 48 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_49 : throughout 49 49 (scanRow bank151 151) = true := by
  decide +kernel

private theorem rows151_50 : throughout 50 50 (scanRow bank151 151) = true := by
  decide +kernel

public theorem eliminated151 : Eliminated 151 :=
  clear_prime verified151 <|
    adjacent rows151_9 <|
    adjacent rows151_13 <|
    adjacent rows151_17 <|
    adjacent rows151_21 <|
    adjacent rows151_25 <|
    adjacent rows151_29 <|
    adjacent rows151_33 <|
    adjacent rows151_37 <|
    adjacent rows151_41 <|
    adjacent rows151_45 <|
    adjacent rows151_46 <|
    adjacent rows151_47 <|
    adjacent rows151_48 <|
    adjacent rows151_49 <|
    rows151_50

end Ouyang.Scans
