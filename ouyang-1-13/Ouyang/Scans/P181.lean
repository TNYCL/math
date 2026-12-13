module

public import Ouyang.Scans.P179
public import Ouyang.Tables.P181

/-!
181 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows181_9 : throughout 9 12 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_13 : throughout 13 16 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_17 : throughout 17 20 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_21 : throughout 21 24 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_25 : throughout 25 28 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_29 : throughout 29 32 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_33 : throughout 33 36 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_37 : throughout 37 40 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_41 : throughout 41 44 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_45 : throughout 45 48 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_49 : throughout 49 52 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_53 : throughout 53 53 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_54 : throughout 54 54 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_55 : throughout 55 55 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_56 : throughout 56 56 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_57 : throughout 57 57 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_58 : throughout 58 58 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_59 : throughout 59 59 (scanRow bank181 181) = true := by
  decide +kernel

private theorem rows181_60 : throughout 60 60 (scanRow bank181 181) = true := by
  decide +kernel

public theorem eliminated181 : Eliminated 181 :=
  clear_prime verified181 <|
    adjacent rows181_9 <|
    adjacent rows181_13 <|
    adjacent rows181_17 <|
    adjacent rows181_21 <|
    adjacent rows181_25 <|
    adjacent rows181_29 <|
    adjacent rows181_33 <|
    adjacent rows181_37 <|
    adjacent rows181_41 <|
    adjacent rows181_45 <|
    adjacent rows181_49 <|
    adjacent rows181_53 <|
    adjacent rows181_54 <|
    adjacent rows181_55 <|
    adjacent rows181_56 <|
    adjacent rows181_57 <|
    adjacent rows181_58 <|
    adjacent rows181_59 <|
    rows181_60

end Ouyang.Scans
