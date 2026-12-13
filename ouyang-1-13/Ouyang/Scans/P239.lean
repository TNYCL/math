module

public import Ouyang.Scans.P233
public import Ouyang.Tables.P239

/-!
239 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows239_9 : throughout 9 12 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_13 : throughout 13 16 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_17 : throughout 17 20 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_21 : throughout 21 24 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_25 : throughout 25 28 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_29 : throughout 29 32 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_33 : throughout 33 36 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_37 : throughout 37 40 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_41 : throughout 41 44 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_45 : throughout 45 48 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_49 : throughout 49 52 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_53 : throughout 53 56 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_57 : throughout 57 60 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_61 : throughout 61 64 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_65 : throughout 65 68 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_69 : throughout 69 72 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_73 : throughout 73 73 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_74 : throughout 74 74 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_75 : throughout 75 75 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_76 : throughout 76 76 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_77 : throughout 77 77 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_78 : throughout 78 78 (scanRow bank239 239) = true := by
  decide +kernel

private theorem rows239_79 : throughout 79 79 (scanRow bank239 239) = true := by
  decide +kernel

public theorem eliminated239 : Eliminated 239 :=
  clear_prime verified239 <|
    adjacent rows239_9 <|
    adjacent rows239_13 <|
    adjacent rows239_17 <|
    adjacent rows239_21 <|
    adjacent rows239_25 <|
    adjacent rows239_29 <|
    adjacent rows239_33 <|
    adjacent rows239_37 <|
    adjacent rows239_41 <|
    adjacent rows239_45 <|
    adjacent rows239_49 <|
    adjacent rows239_53 <|
    adjacent rows239_57 <|
    adjacent rows239_61 <|
    adjacent rows239_65 <|
    adjacent rows239_69 <|
    adjacent rows239_73 <|
    adjacent rows239_74 <|
    adjacent rows239_75 <|
    adjacent rows239_76 <|
    adjacent rows239_77 <|
    adjacent rows239_78 <|
    rows239_79

end Ouyang.Scans
