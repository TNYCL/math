module

public import Ouyang.Scans.P241
public import Ouyang.Tables.P251

/-!
251 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows251_9 : throughout 9 12 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_13 : throughout 13 16 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_17 : throughout 17 20 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_21 : throughout 21 24 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_25 : throughout 25 28 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_29 : throughout 29 32 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_33 : throughout 33 36 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_37 : throughout 37 40 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_41 : throughout 41 44 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_45 : throughout 45 48 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_49 : throughout 49 52 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_53 : throughout 53 56 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_57 : throughout 57 60 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_61 : throughout 61 64 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_65 : throughout 65 68 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_69 : throughout 69 72 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_73 : throughout 73 76 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_77 : throughout 77 77 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_78 : throughout 78 78 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_79 : throughout 79 79 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_80 : throughout 80 80 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_81 : throughout 81 81 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_82 : throughout 82 82 (scanRow bank251 251) = true := by
  decide +kernel

private theorem rows251_83 : throughout 83 83 (scanRow bank251 251) = true := by
  decide +kernel

public theorem eliminated251 : Eliminated 251 :=
  clear_prime verified251 <|
    adjacent rows251_9 <|
    adjacent rows251_13 <|
    adjacent rows251_17 <|
    adjacent rows251_21 <|
    adjacent rows251_25 <|
    adjacent rows251_29 <|
    adjacent rows251_33 <|
    adjacent rows251_37 <|
    adjacent rows251_41 <|
    adjacent rows251_45 <|
    adjacent rows251_49 <|
    adjacent rows251_53 <|
    adjacent rows251_57 <|
    adjacent rows251_61 <|
    adjacent rows251_65 <|
    adjacent rows251_69 <|
    adjacent rows251_73 <|
    adjacent rows251_77 <|
    adjacent rows251_78 <|
    adjacent rows251_79 <|
    adjacent rows251_80 <|
    adjacent rows251_81 <|
    adjacent rows251_82 <|
    rows251_83

end Ouyang.Scans
