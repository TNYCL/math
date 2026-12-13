module

public import Ouyang.Scans.P131
public import Ouyang.Tables.P137

/-!
137 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows137_9 : throughout 9 12 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_13 : throughout 13 16 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_17 : throughout 17 20 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_21 : throughout 21 24 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_25 : throughout 25 28 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_29 : throughout 29 32 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_33 : throughout 33 36 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_37 : throughout 37 37 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_38 : throughout 38 38 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_39 : throughout 39 39 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_40 : throughout 40 40 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_41 : throughout 41 41 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_42 : throughout 42 42 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_43 : throughout 43 43 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_44 : throughout 44 44 (scanRow bank137 137) = true := by
  decide +kernel

private theorem rows137_45 : throughout 45 45 (scanRow bank137 137) = true := by
  decide +kernel

public theorem eliminated137 : Eliminated 137 :=
  clear_prime verified137 <|
    adjacent rows137_9 <|
    adjacent rows137_13 <|
    adjacent rows137_17 <|
    adjacent rows137_21 <|
    adjacent rows137_25 <|
    adjacent rows137_29 <|
    adjacent rows137_33 <|
    adjacent rows137_37 <|
    adjacent rows137_38 <|
    adjacent rows137_39 <|
    adjacent rows137_40 <|
    adjacent rows137_41 <|
    adjacent rows137_42 <|
    adjacent rows137_43 <|
    adjacent rows137_44 <|
    rows137_45

end Ouyang.Scans
