module

public import Ouyang.Scans.P197
public import Ouyang.Tables.P199

/-!
199 asalı için eksiksiz aralık denetimi. verification/emit_scans.py ile üretildi.
-/
namespace Ouyang.Scans
open Tables

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem rows199_9 : throughout 9 12 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_13 : throughout 13 16 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_17 : throughout 17 20 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_21 : throughout 21 24 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_25 : throughout 25 28 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_29 : throughout 29 32 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_33 : throughout 33 36 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_37 : throughout 37 40 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_41 : throughout 41 44 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_45 : throughout 45 48 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_49 : throughout 49 52 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_53 : throughout 53 56 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_57 : throughout 57 60 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_61 : throughout 61 61 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_62 : throughout 62 62 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_63 : throughout 63 63 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_64 : throughout 64 64 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_65 : throughout 65 65 (scanRow bank199 199) = true := by
  decide +kernel

private theorem rows199_66 : throughout 66 66 (scanRow bank199 199) = true := by
  decide +kernel

public theorem eliminated199 : Eliminated 199 :=
  clear_prime verified199 <|
    adjacent rows199_9 <|
    adjacent rows199_13 <|
    adjacent rows199_17 <|
    adjacent rows199_21 <|
    adjacent rows199_25 <|
    adjacent rows199_29 <|
    adjacent rows199_33 <|
    adjacent rows199_37 <|
    adjacent rows199_41 <|
    adjacent rows199_45 <|
    adjacent rows199_49 <|
    adjacent rows199_53 <|
    adjacent rows199_57 <|
    adjacent rows199_61 <|
    adjacent rows199_62 <|
    adjacent rows199_63 <|
    adjacent rows199_64 <|
    adjacent rows199_65 <|
    rows199_66

end Ouyang.Scans
