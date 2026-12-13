module

public import Ouyang.Scans.P151
public import Ouyang.Tables.P157

/-!
157 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows157_9 : throughout 9 12 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_13 : throughout 13 16 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_17 : throughout 17 20 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_21 : throughout 21 24 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_25 : throughout 25 28 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_29 : throughout 29 32 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_33 : throughout 33 36 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_37 : throughout 37 40 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_41 : throughout 41 44 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_45 : throughout 45 45 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_46 : throughout 46 46 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_47 : throughout 47 47 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_48 : throughout 48 48 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_49 : throughout 49 49 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_50 : throughout 50 50 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_51 : throughout 51 51 (scanRow bank157 157) = true := by
  decide +kernel

private theorem rows157_52 : throughout 52 52 (scanRow bank157 157) = true := by
  decide +kernel

public theorem eliminated157 : Eliminated 157 :=
  clear_prime verified157 <|
    adjacent rows157_9 <|
    adjacent rows157_13 <|
    adjacent rows157_17 <|
    adjacent rows157_21 <|
    adjacent rows157_25 <|
    adjacent rows157_29 <|
    adjacent rows157_33 <|
    adjacent rows157_37 <|
    adjacent rows157_41 <|
    adjacent rows157_45 <|
    adjacent rows157_46 <|
    adjacent rows157_47 <|
    adjacent rows157_48 <|
    adjacent rows157_49 <|
    adjacent rows157_50 <|
    adjacent rows157_51 <|
    rows157_52

end Ouyang.Scans
