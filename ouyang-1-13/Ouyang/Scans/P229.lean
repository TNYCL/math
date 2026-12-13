module

public import Ouyang.Scans.P227
public import Ouyang.Tables.P229

/-!
229 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows229_9 : throughout 9 12 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_13 : throughout 13 16 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_17 : throughout 17 20 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_21 : throughout 21 24 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_25 : throughout 25 28 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_29 : throughout 29 32 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_33 : throughout 33 36 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_37 : throughout 37 40 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_41 : throughout 41 44 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_45 : throughout 45 48 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_49 : throughout 49 52 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_53 : throughout 53 56 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_57 : throughout 57 60 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_61 : throughout 61 64 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_65 : throughout 65 68 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_69 : throughout 69 69 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_70 : throughout 70 70 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_71 : throughout 71 71 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_72 : throughout 72 72 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_73 : throughout 73 73 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_74 : throughout 74 74 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_75 : throughout 75 75 (scanRow bank229 229) = true := by
  decide +kernel

private theorem rows229_76 : throughout 76 76 (scanRow bank229 229) = true := by
  decide +kernel

public theorem eliminated229 : Eliminated 229 :=
  clear_prime verified229 <|
    adjacent rows229_9 <|
    adjacent rows229_13 <|
    adjacent rows229_17 <|
    adjacent rows229_21 <|
    adjacent rows229_25 <|
    adjacent rows229_29 <|
    adjacent rows229_33 <|
    adjacent rows229_37 <|
    adjacent rows229_41 <|
    adjacent rows229_45 <|
    adjacent rows229_49 <|
    adjacent rows229_53 <|
    adjacent rows229_57 <|
    adjacent rows229_61 <|
    adjacent rows229_65 <|
    adjacent rows229_69 <|
    adjacent rows229_70 <|
    adjacent rows229_71 <|
    adjacent rows229_72 <|
    adjacent rows229_73 <|
    adjacent rows229_74 <|
    adjacent rows229_75 <|
    rows229_76

end Ouyang.Scans
