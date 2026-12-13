module

public import Ouyang.Scans.P113
public import Ouyang.Tables.P127

/-!
127 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows127_9 : throughout 9 12 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_13 : throughout 13 16 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_17 : throughout 17 20 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_21 : throughout 21 24 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_25 : throughout 25 28 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_29 : throughout 29 32 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_33 : throughout 33 36 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_37 : throughout 37 37 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_38 : throughout 38 38 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_39 : throughout 39 39 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_40 : throughout 40 40 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_41 : throughout 41 41 (scanRow bank127 127) = true := by
  decide +kernel

private theorem rows127_42 : throughout 42 42 (scanRow bank127 127) = true := by
  decide +kernel

public theorem eliminated127 : Eliminated 127 :=
  clear_prime verified127 <|
    adjacent rows127_9 <|
    adjacent rows127_13 <|
    adjacent rows127_17 <|
    adjacent rows127_21 <|
    adjacent rows127_25 <|
    adjacent rows127_29 <|
    adjacent rows127_33 <|
    adjacent rows127_37 <|
    adjacent rows127_38 <|
    adjacent rows127_39 <|
    adjacent rows127_40 <|
    adjacent rows127_41 <|
    rows127_42

end Ouyang.Scans
