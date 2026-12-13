module

public import Ouyang.Scans.P239
public import Ouyang.Tables.P241

/-!
241 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows241_9 : throughout 9 12 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_13 : throughout 13 16 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_17 : throughout 17 20 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_21 : throughout 21 24 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_25 : throughout 25 28 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_29 : throughout 29 32 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_33 : throughout 33 36 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_37 : throughout 37 40 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_41 : throughout 41 44 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_45 : throughout 45 48 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_49 : throughout 49 52 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_53 : throughout 53 56 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_57 : throughout 57 60 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_61 : throughout 61 64 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_65 : throughout 65 68 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_69 : throughout 69 72 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_73 : throughout 73 73 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_74 : throughout 74 74 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_75 : throughout 75 75 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_76 : throughout 76 76 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_77 : throughout 77 77 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_78 : throughout 78 78 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_79 : throughout 79 79 (scanRow bank241 241) = true := by
  decide +kernel

private theorem rows241_80 : throughout 80 80 (scanRow bank241 241) = true := by
  decide +kernel

public theorem eliminated241 : Eliminated 241 :=
  clear_prime verified241 <|
    adjacent rows241_9 <|
    adjacent rows241_13 <|
    adjacent rows241_17 <|
    adjacent rows241_21 <|
    adjacent rows241_25 <|
    adjacent rows241_29 <|
    adjacent rows241_33 <|
    adjacent rows241_37 <|
    adjacent rows241_41 <|
    adjacent rows241_45 <|
    adjacent rows241_49 <|
    adjacent rows241_53 <|
    adjacent rows241_57 <|
    adjacent rows241_61 <|
    adjacent rows241_65 <|
    adjacent rows241_69 <|
    adjacent rows241_73 <|
    adjacent rows241_74 <|
    adjacent rows241_75 <|
    adjacent rows241_76 <|
    adjacent rows241_77 <|
    adjacent rows241_78 <|
    adjacent rows241_79 <|
    rows241_80

end Ouyang.Scans
