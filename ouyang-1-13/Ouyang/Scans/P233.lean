module

public import Ouyang.Scans.P229
public import Ouyang.Tables.P233

/-!
233 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows233_9 : throughout 9 12 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_13 : throughout 13 16 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_17 : throughout 17 20 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_21 : throughout 21 24 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_25 : throughout 25 28 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_29 : throughout 29 32 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_33 : throughout 33 36 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_37 : throughout 37 40 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_41 : throughout 41 44 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_45 : throughout 45 48 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_49 : throughout 49 52 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_53 : throughout 53 56 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_57 : throughout 57 60 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_61 : throughout 61 64 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_65 : throughout 65 68 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_69 : throughout 69 69 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_70 : throughout 70 70 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_71 : throughout 71 71 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_72 : throughout 72 72 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_73 : throughout 73 73 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_74 : throughout 74 74 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_75 : throughout 75 75 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_76 : throughout 76 76 (scanRow bank233 233) = true := by
  decide +kernel

private theorem rows233_77 : throughout 77 77 (scanRow bank233 233) = true := by
  decide +kernel

public theorem eliminated233 : Eliminated 233 :=
  clear_prime verified233 <|
    adjacent rows233_9 <|
    adjacent rows233_13 <|
    adjacent rows233_17 <|
    adjacent rows233_21 <|
    adjacent rows233_25 <|
    adjacent rows233_29 <|
    adjacent rows233_33 <|
    adjacent rows233_37 <|
    adjacent rows233_41 <|
    adjacent rows233_45 <|
    adjacent rows233_49 <|
    adjacent rows233_53 <|
    adjacent rows233_57 <|
    adjacent rows233_61 <|
    adjacent rows233_65 <|
    adjacent rows233_69 <|
    adjacent rows233_70 <|
    adjacent rows233_71 <|
    adjacent rows233_72 <|
    adjacent rows233_73 <|
    adjacent rows233_74 <|
    adjacent rows233_75 <|
    adjacent rows233_76 <|
    rows233_77

end Ouyang.Scans
