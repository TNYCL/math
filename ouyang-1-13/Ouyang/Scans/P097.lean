module

public import Ouyang.Scans.P089
public import Ouyang.Tables.P097

/-!
97 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows97_9 : throughout 9 12 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_13 : throughout 13 16 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_17 : throughout 17 20 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_21 : throughout 21 24 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_25 : throughout 25 25 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_26 : throughout 26 26 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_27 : throughout 27 27 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_28 : throughout 28 28 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_29 : throughout 29 29 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_30 : throughout 30 30 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_31 : throughout 31 31 (scanRow bank97 97) = true := by
  decide +kernel

private theorem rows97_32 : throughout 32 32 (scanRow bank97 97) = true := by
  decide +kernel

public theorem eliminated97 : Eliminated 97 :=
  clear_prime verified97 <|
    adjacent rows97_9 <|
    adjacent rows97_13 <|
    adjacent rows97_17 <|
    adjacent rows97_21 <|
    adjacent rows97_25 <|
    adjacent rows97_26 <|
    adjacent rows97_27 <|
    adjacent rows97_28 <|
    adjacent rows97_29 <|
    adjacent rows97_30 <|
    adjacent rows97_31 <|
    rows97_32

end Ouyang.Scans
