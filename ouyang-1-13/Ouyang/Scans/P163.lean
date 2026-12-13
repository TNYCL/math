module

public import Ouyang.Scans.P157
public import Ouyang.Tables.P163

/-!
163 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows163_9 : throughout 9 12 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_13 : throughout 13 16 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_17 : throughout 17 20 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_21 : throughout 21 24 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_25 : throughout 25 28 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_29 : throughout 29 32 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_33 : throughout 33 36 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_37 : throughout 37 40 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_41 : throughout 41 44 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_45 : throughout 45 48 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_49 : throughout 49 49 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_50 : throughout 50 50 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_51 : throughout 51 51 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_52 : throughout 52 52 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_53 : throughout 53 53 (scanRow bank163 163) = true := by
  decide +kernel

private theorem rows163_54 : throughout 54 54 (scanRow bank163 163) = true := by
  decide +kernel

public theorem eliminated163 : Eliminated 163 :=
  clear_prime verified163 <|
    adjacent rows163_9 <|
    adjacent rows163_13 <|
    adjacent rows163_17 <|
    adjacent rows163_21 <|
    adjacent rows163_25 <|
    adjacent rows163_29 <|
    adjacent rows163_33 <|
    adjacent rows163_37 <|
    adjacent rows163_41 <|
    adjacent rows163_45 <|
    adjacent rows163_49 <|
    adjacent rows163_50 <|
    adjacent rows163_51 <|
    adjacent rows163_52 <|
    adjacent rows163_53 <|
    rows163_54

end Ouyang.Scans
