module

public import Ouyang.Scans.P223
public import Ouyang.Tables.P227

/-!
227 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows227_9 : throughout 9 12 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_13 : throughout 13 16 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_17 : throughout 17 20 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_21 : throughout 21 24 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_25 : throughout 25 28 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_29 : throughout 29 32 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_33 : throughout 33 36 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_37 : throughout 37 40 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_41 : throughout 41 44 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_45 : throughout 45 48 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_49 : throughout 49 52 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_53 : throughout 53 56 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_57 : throughout 57 60 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_61 : throughout 61 64 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_65 : throughout 65 68 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_69 : throughout 69 69 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_70 : throughout 70 70 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_71 : throughout 71 71 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_72 : throughout 72 72 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_73 : throughout 73 73 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_74 : throughout 74 74 (scanRow bank227 227) = true := by
  decide +kernel

private theorem rows227_75 : throughout 75 75 (scanRow bank227 227) = true := by
  decide +kernel

public theorem eliminated227 : Eliminated 227 :=
  clear_prime verified227 <|
    adjacent rows227_9 <|
    adjacent rows227_13 <|
    adjacent rows227_17 <|
    adjacent rows227_21 <|
    adjacent rows227_25 <|
    adjacent rows227_29 <|
    adjacent rows227_33 <|
    adjacent rows227_37 <|
    adjacent rows227_41 <|
    adjacent rows227_45 <|
    adjacent rows227_49 <|
    adjacent rows227_53 <|
    adjacent rows227_57 <|
    adjacent rows227_61 <|
    adjacent rows227_65 <|
    adjacent rows227_69 <|
    adjacent rows227_70 <|
    adjacent rows227_71 <|
    adjacent rows227_72 <|
    adjacent rows227_73 <|
    adjacent rows227_74 <|
    rows227_75

end Ouyang.Scans
