module

public import Ouyang.Scans.P191
public import Ouyang.Tables.P193

/-!
193 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows193_9 : throughout 9 12 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_13 : throughout 13 16 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_17 : throughout 17 20 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_21 : throughout 21 24 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_25 : throughout 25 28 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_29 : throughout 29 32 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_33 : throughout 33 36 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_37 : throughout 37 40 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_41 : throughout 41 44 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_45 : throughout 45 48 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_49 : throughout 49 52 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_53 : throughout 53 56 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_57 : throughout 57 57 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_58 : throughout 58 58 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_59 : throughout 59 59 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_60 : throughout 60 60 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_61 : throughout 61 61 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_62 : throughout 62 62 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_63 : throughout 63 63 (scanRow bank193 193) = true := by
  decide +kernel

private theorem rows193_64 : throughout 64 64 (scanRow bank193 193) = true := by
  decide +kernel

public theorem eliminated193 : Eliminated 193 :=
  clear_prime verified193 <|
    adjacent rows193_9 <|
    adjacent rows193_13 <|
    adjacent rows193_17 <|
    adjacent rows193_21 <|
    adjacent rows193_25 <|
    adjacent rows193_29 <|
    adjacent rows193_33 <|
    adjacent rows193_37 <|
    adjacent rows193_41 <|
    adjacent rows193_45 <|
    adjacent rows193_49 <|
    adjacent rows193_53 <|
    adjacent rows193_57 <|
    adjacent rows193_58 <|
    adjacent rows193_59 <|
    adjacent rows193_60 <|
    adjacent rows193_61 <|
    adjacent rows193_62 <|
    adjacent rows193_63 <|
    rows193_64

end Ouyang.Scans
