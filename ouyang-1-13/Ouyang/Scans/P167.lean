module

public import Ouyang.Scans.P163
public import Ouyang.Tables.P167

/-!
167 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows167_9 : throughout 9 12 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_13 : throughout 13 16 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_17 : throughout 17 20 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_21 : throughout 21 24 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_25 : throughout 25 28 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_29 : throughout 29 32 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_33 : throughout 33 36 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_37 : throughout 37 40 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_41 : throughout 41 44 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_45 : throughout 45 48 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_49 : throughout 49 49 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_50 : throughout 50 50 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_51 : throughout 51 51 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_52 : throughout 52 52 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_53 : throughout 53 53 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_54 : throughout 54 54 (scanRow bank167 167) = true := by
  decide +kernel

private theorem rows167_55 : throughout 55 55 (scanRow bank167 167) = true := by
  decide +kernel

public theorem eliminated167 : Eliminated 167 :=
  clear_prime verified167 <|
    adjacent rows167_9 <|
    adjacent rows167_13 <|
    adjacent rows167_17 <|
    adjacent rows167_21 <|
    adjacent rows167_25 <|
    adjacent rows167_29 <|
    adjacent rows167_33 <|
    adjacent rows167_37 <|
    adjacent rows167_41 <|
    adjacent rows167_45 <|
    adjacent rows167_49 <|
    adjacent rows167_50 <|
    adjacent rows167_51 <|
    adjacent rows167_52 <|
    adjacent rows167_53 <|
    adjacent rows167_54 <|
    rows167_55

end Ouyang.Scans
