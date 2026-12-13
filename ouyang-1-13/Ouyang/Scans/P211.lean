module

public import Ouyang.Scans.P199
public import Ouyang.Tables.P211

/-!
211 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows211_9 : throughout 9 12 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_13 : throughout 13 16 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_17 : throughout 17 20 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_21 : throughout 21 24 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_25 : throughout 25 28 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_29 : throughout 29 32 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_33 : throughout 33 36 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_37 : throughout 37 40 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_41 : throughout 41 44 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_45 : throughout 45 48 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_49 : throughout 49 52 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_53 : throughout 53 56 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_57 : throughout 57 60 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_61 : throughout 61 64 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_65 : throughout 65 65 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_66 : throughout 66 66 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_67 : throughout 67 67 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_68 : throughout 68 68 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_69 : throughout 69 69 (scanRow bank211 211) = true := by
  decide +kernel

private theorem rows211_70 : throughout 70 70 (scanRow bank211 211) = true := by
  decide +kernel

public theorem eliminated211 : Eliminated 211 :=
  clear_prime verified211 <|
    adjacent rows211_9 <|
    adjacent rows211_13 <|
    adjacent rows211_17 <|
    adjacent rows211_21 <|
    adjacent rows211_25 <|
    adjacent rows211_29 <|
    adjacent rows211_33 <|
    adjacent rows211_37 <|
    adjacent rows211_41 <|
    adjacent rows211_45 <|
    adjacent rows211_49 <|
    adjacent rows211_53 <|
    adjacent rows211_57 <|
    adjacent rows211_61 <|
    adjacent rows211_65 <|
    adjacent rows211_66 <|
    adjacent rows211_67 <|
    adjacent rows211_68 <|
    adjacent rows211_69 <|
    rows211_70

end Ouyang.Scans
